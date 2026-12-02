import DistributedAlgorithms.SharedMemory.WeightedFlagCells
import DistributedAlgorithms.SharedMemory.WeaklySynchronousFacets

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

open DistributedAlgorithms.SetAgreementDecisions

variable {n m : Nat} {J : Finset (Fin n)}

/-- The facet opposite owner `p` in a full flag representation. -/
def FlagRep.facet (R : FlagRep J m) (p : {i // i ∈ J}) : Finset (FlagVertex n) :=
  R.cell.erase (R.vertex p)

theorem FlagRep.facet_owners (R : FlagRep J m) (p : {i // i ∈ J}) :
    (R.facet p).image FlagVertex.owner = J.erase p.val := by
  ext a
  constructor
  · rintro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
    obtain ⟨i, rfl⟩ := (R.mem_cell_iff v).mp mem
    refine Finset.mem_erase.mpr ⟨?_, i.property⟩
    intro eq
    exact ne (congrArg R.vertex (Subtype.ext eq))
  · intro h
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
    let i : {i // i ∈ J} := ⟨a, mem⟩
    refine Finset.mem_image.mpr ⟨R.vertex i, ?_, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun eq => ne (congrArg FlagVertex.owner eq), R.vertex_mem_cell i⟩

private theorem erase_owner_injective {p q : Fin n} (hp : p ∈ J)
    (same : J.erase p = J.erase q) : p = q := by
  by_contra ne
  have mem : p ∈ J.erase q := Finset.mem_erase.mpr ⟨ne, hp⟩
  rw [← same] at mem
  exact (Finset.notMem_erase p J) mem

private theorem mem_incident_facet_iff (R : FlagRep J m) (p : {i // i ∈ J})
    (C : Finset (FlagVertex n)) :
    C ∈ (weightedFlagCells m J).filter (fun cell => R.facet p ∈ cell.image cell.erase) ↔
      ∃ S : FlagRep J m, S.cell = C ∧ S.facet p = R.facet p := by
  constructor
  · intro h
    obtain ⟨full, incident⟩ := Finset.mem_filter.mp h
    obtain ⟨S, rfl⟩ := mem_weightedFlagCells.mp full
    obtain ⟨v, hv, eraseEq⟩ := Finset.mem_image.mp incident
    obtain ⟨q, rfl⟩ := (S.mem_cell_iff v).mp hv
    have same : J.erase q.val = J.erase p.val := by
      rw [← S.facet_owners q, ← R.facet_owners p]
      exact congrArg (Finset.image FlagVertex.owner) eraseEq
    have eq : q = p := Subtype.ext (erase_owner_injective q.property same)
    exact ⟨S, rfl, eq ▸ eraseEq⟩
  · rintro ⟨S, rfl, eq⟩
    exact Finset.mem_filter.mpr ⟨mem_weightedFlagCells.mpr ⟨S, rfl⟩,
      Finset.mem_image.mpr ⟨S.vertex p, S.vertex_mem_cell p, eq⟩⟩

/-- The finite incidence alternatives to prove for each erased full cell. -/
def FlagFacetClassification (n m : Nat) : Prop :=
  ∀ (J : Finset (Fin n)) (R : FlagRep J m) (p : {i // i ∈ J}), 1 < J.card →
    ((R.facet p ∈ weightedFlagCells m (J.erase p.val)) ∧
      ∀ S : FlagRep J m, S.facet p = R.facet p → S = R) ∨
    (R.facet p ∉ weightedFlagCells m (J.erase p.val) ∧
      ∃ S : FlagRep J m, S ≠ R ∧ S.facet p = R.facet p ∧
        ∀ T : FlagRep J m, T.facet p = R.facet p → T = R ∨ T = S)

theorem weighted_face_chains (classification : FlagFacetClassification n m) :
    ∃ K : FaceChains (Fin n) (FlagVertex n),
      ∀ A C, C ∈ K.cells A → ∃ R : FlagRep A m, R.cell = C := by
  classical
  have incidence (A : Finset (Fin n)) (many : 1 < A.card) :
      ∃ L R : Multiset (Finset (FlagVertex n)),
        boundary (weightedFlagCells m A) + (L + L) =
          (∑ a ∈ A, (weightedFlagCells m (A.erase a)).val) + (R + R) := by
    apply pair_cancellation_of_count_parity
    intro facet
    rw [boundary_count_eq_incident_cells, erased_faces_count]
    let full := (weightedFlagCells m A).filter (fun C => facet ∈ C.image C.erase)
    let lower := A.filter (fun a => facet ∈ weightedFlagCells m (A.erase a))
    change full.card % 2 = lower.card % 2
    by_cases hfull : full.Nonempty
    · obtain ⟨C, hC⟩ := hfull
      obtain ⟨isFull, occurs⟩ := Finset.mem_filter.mp hC
      obtain ⟨R, rfl⟩ := mem_weightedFlagCells.mp isFull
      obtain ⟨v, hmem, same⟩ := Finset.mem_image.mp occurs
      obtain ⟨p, rfl⟩ := (R.mem_cell_iff v).mp hmem
      change R.facet p = facet at same
      have possible {a : Fin n} (ha : a ∈ lower) : a = p.val := by
        obtain ⟨inA, lowerCell⟩ := Finset.mem_filter.mp ha
        obtain ⟨S, eq⟩ := mem_weightedFlagCells.mp lowerCell
        have support : A.erase a = A.erase p.val := by
          rw [← S.owners_cell, ← R.facet_owners p]
          exact congrArg (Finset.image FlagVertex.owner) (eq.trans same.symm)
        exact erase_owner_injective inA support
      rcases classification A R p many with ⟨boundaryMem, unique⟩ | ⟨interiorNot, S, ne, eq, only⟩
      · have lowerEq : lower = {p.val} := by
          ext a
          refine ⟨fun h => Finset.mem_singleton.mpr (possible h), ?_⟩
          rintro h
          have ea := Finset.mem_singleton.mp h
          subst a
          exact Finset.mem_filter.mpr ⟨p.property, same ▸ boundaryMem⟩
        have fullEq : full = {R.cell} := by
          ext T
          change T ∈ (weightedFlagCells m A).filter
            (fun C => facet ∈ C.image C.erase) ↔ T ∈ {R.cell}
          rw [← same, mem_incident_facet_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨U, rfl, h⟩
            rw [unique U h]
          · rintro rfl
            exact ⟨R, rfl, rfl⟩
        simp [fullEq, lowerEq]
      · have lowerEq : lower = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          have ea := possible ha
          subst a
          apply interiorNot
          rw [same]
          exact (Finset.mem_filter.mp ha).2
        have fullEq : full = {R.cell, S.cell} := by
          subst facet
          ext T
          change T ∈ (weightedFlagCells m A).filter
            (fun C => R.facet p ∈ C.image C.erase) ↔ T ∈ {R.cell, S.cell}
          rw [mem_incident_facet_iff]
          constructor
          · rintro ⟨U, rfl, h⟩
            rcases only U h with rfl | rfl <;> simp
          · intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact ⟨R, h.symm, rfl⟩
            · exact ⟨S, (Finset.mem_singleton.mp h).symm, eq⟩
        have different : R.cell ≠ S.cell :=
          fun h => ne (FlagRep.eq_of_cell_eq h.symm)
        simp [fullEq, lowerEq, different]
    · have fullEq : full = ∅ := Finset.not_nonempty_iff_eq_empty.mp hfull
      have lowerEq : lower = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨inA, hcell⟩ := Finset.mem_filter.mp ha
        obtain ⟨S, eq⟩ := mem_weightedFlagCells.mp hcell
        have hI : (A.erase a).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem inA]
          omega
        let T := S.extendToFace hI
        have incident : T.cell ∈ full := Finset.mem_filter.mpr
          ⟨mem_weightedFlagCells.mpr ⟨T, rfl⟩,
            Finset.mem_image.mpr ⟨T.vertex ⟨a, inA⟩, T.vertex_mem_cell _,
              (FlagRep.extendToFace_cell_erase inA hI S).trans eq⟩⟩
        exact hfull ⟨T.cell, incident⟩
      simp [fullEq, lowerEq]
  exact ⟨⟨weightedFlagCells m, fun _ _ _ h => weightedFlagCells_dimension h,
    fun a => by simp [weightedFlagCells_singleton_card], incidence⟩,
    fun _ _ h => mem_weightedFlagCells.mp h⟩

/-- The boundary/interior dichotomy yields one incident cell for a boundary
facet and two for each interior facet. -/
theorem weighted_facet_classification (n m : Nat) : FlagFacetClassification n m := by
  intro J R p many
  have nonempty : (J.erase p.val).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem p.property]
    omega
  rcases R.missing_owner_facet_dichotomy p.property nonempty with
    ⟨_, lower, eq, _, unique⟩ | ⟨interior, S, ne, _, eq, only⟩
  · left
    refine ⟨mem_weightedFlagCells.mpr ⟨lower, eq⟩, fun T same => ?_⟩
    apply unique T
    change R.facet p ⊆ T.cell
    rw [← same]
    exact Finset.erase_subset _ _
  · right
    refine ⟨?_, S, ne, eq, fun T same => ?_⟩
    · intro lowerMem
      obtain ⟨lower, hlower⟩ := mem_weightedFlagCells.mp lowerMem
      obtain ⟨i, different, active⟩ := interior
      have mem : R.vertex i ∈ R.facet p :=
        Finset.mem_erase.mpr ⟨fun h => different (congrArg FlagVertex.owner h),
          R.vertex_mem_cell i⟩
      rw [← hlower] at mem
      obtain ⟨j, same⟩ := (lower.mem_cell_iff _).mp mem
      rw [← same, lower.vertex_activeActors] at active
      have impossible : p.val ∈ J.erase p.val := by
        rcases Finset.mem_union.mp active with h | h
        · exact lower.stem_actors_subset h
        · exact lower.flag.subset j h
      exact (Finset.notMem_erase _ _) impossible
    · apply only T
      change R.facet p ⊆ T.cell
      rw [← same]
      exact Finset.erase_subset _ _

theorem exists_weighted_flag_chains (n m : Nat) :
    ∃ K : FaceChains (Fin n) (FlagVertex n),
      ∀ A C, C ∈ K.cells A → ∃ R : FlagRep A m, R.cell = C :=
  weighted_face_chains (weighted_facet_classification n m)

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
