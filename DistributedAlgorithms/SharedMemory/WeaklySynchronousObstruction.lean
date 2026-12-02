import DistributedAlgorithms.SharedMemory.WeaklySynchronousCover
import DistributedAlgorithms.SharedMemory.WeaklySynchronousFlags
import DistributedAlgorithms.SetAgreementDecisions

/-! The Sperner contradiction for the weighted flag cells of the weakly
synchronous schedule model. -/
namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

open DistributedAlgorithms.SetAgreementDecisions

variable {k : Nat} {Local Msg V : Type}

/-- The decision obligations at a single, distinctly labelled input vector,
including provenance from the actors in each finite prefix. -/
structure BlockDecisionContract (P : Protocol (k + 1) Local Msg V)
    (c : Config (k + 1) Local Msg V) (labels : Fin (k + 1) ↪ V) : Prop where
  progress : ∀ stream : InfBlockSchedule (k + 1), ∃ r i v,
    hasDecided (run P c (takePrefix stream r)).record i v
  provenance : ∀ blocks i v, hasDecided (run P c blocks).record i v →
    ∃ j ∈ activeActors blocks, labels j = v
  agreement : ∀ blocks, ∃ values : Finset V, values.card ≤ k ∧
    ∀ i v, hasDecided (run P c blocks).record i v → v ∈ values

/-- Once the finite boundary chains have been established, a distinctly
coloured cell realizes all its decisions together in its raw stem. -/
theorem contradiction_of_flag_chains (P : Protocol (k + 1) Local Msg V)
    (c : Config (k + 1) Local Msg V) (labels : Fin (k + 1) ↪ V)
    (contract : BlockDecisionContract P c labels)
    (chains : ∀ m : Nat, ∃ K : FaceChains (Fin (k + 1)) (FlagVertex (k + 1)),
      ∀ A C, C ∈ K.cells A → ∃ R : FlagRep A m, R.cell = C) : False := by
  classical
  obtain ⟨N, bounded⟩ := uniform_decision_prefix P c contract.progress
  let q := k + 1
  let cutoff := q * N
  let threshold := cutoff + q + q
  obtain ⟨K, realize⟩ := chains threshold
  let fallback : Block q := ⟨{⟨0, Nat.zero_lt_succ k⟩}, Finset.singleton_nonempty _⟩
  let witness (vertex : FlagVertex q) (j : Fin q) :=
    ∃ blocks i, blocks <+: vertex.schedule ∧ weight blocks ≤ cutoff + q ∧
      j ∈ activeActors blocks ∧ hasDecided (run P c blocks).record i (labels j)
  have haveWitness (vertex : FlagVertex q) (enough : cutoff ≤ weight vertex.schedule) :
      ∃ j, witness vertex j := by
    obtain ⟨blocks, sub, reaches, close⟩ :=
      exists_prefix_near_weight vertex.schedule cutoff enough
    have long : N ≤ blocks.length :=
      Nat.le_of_mul_le_mul_left (reaches.trans (weight_le_population_times_length blocks)) (by omega)
    obtain ⟨i, v, event⟩ := prefix_decision_of_length_bound P c N bounded fallback blocks long
    obtain ⟨j, hj, eq⟩ := contract.provenance blocks i v event
    exact ⟨j, blocks, i, sub, close, hj, eq.symm ▸ event⟩
  let color (v : FlagVertex q) : Fin q :=
    if h : cutoff ≤ weight v.schedule then (haveWitness v h).choose else ⟨0, Nat.zero_lt_succ k⟩
  have colorWitness {A : Finset (Fin q)} (R : FlagRep A threshold) (i : {i // i ∈ A}) :
      witness (R.vertex i) (color (R.vertex i)) := by
    have high : threshold < weight (R.vertex i).schedule := R.vertex_weight_gt_cutoff i
    have lower : cutoff ≤ threshold := by dsimp [threshold]; omega
    have enough := lower.trans (Nat.le_of_lt high)
    simp only [color, dite_eq_left enough]
    exact (haveWitness (R.vertex i) enough).choose_spec
  have carried (A : Finset (Fin q)) (_ : A.Nonempty)
      (C : Finset (FlagVertex q)) (hc : C ∈ K.cells A) : C.image color ⊆ A := by
    obtain ⟨R, rfl⟩ := realize A C hc
    rintro j hj
    obtain ⟨vertex, hv, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i, rfl⟩ := (R.mem_cell_iff vertex).1 hv
    obtain ⟨blocks, _, sub, _, seen, _⟩ := colorWitness R i
    obtain ⟨B, hB, hActor⟩ := mem_activeActors_iff.1 seen
    have occurs := mem_activeActors_iff.2 ⟨B, sub.subset hB, hActor⟩
    rw [R.vertex_activeActors] at occurs
    rcases Finset.mem_union.mp occurs with hs | hv
    · exact R.stem_actors_subset hs
    · exact R.flag.subset i hv
  obtain ⟨C, hc, colors⟩ := sperner_cell K color carried
  obtain ⟨R, rfl⟩ := realize Finset.univ C hc
  obtain ⟨values, bound, accepts⟩ := contract.agreement R.stem
  have includeAll : ((Finset.univ : Finset (Fin q)).image labels) ⊆ values := by
    rintro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hj : j ∈ R.cell.image color := colors.symm ▸ Finset.mem_univ j
    obtain ⟨vertex, hm, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i, rfl⟩ := (R.mem_cell_iff vertex).1 hm
    obtain ⟨blocks, decider, sub, close, _, decision⟩ := colorWitness R i
    have hsize : (R.flag.view i).card ≤ q := by
      simpa using (Finset.card_le_univ (R.flag.view i))
    have beyond := R.cutoff_lt i
    have fine : weight blocks ≤ weight R.stem := by dsimp [threshold] at beyond; omega
    have raw : blocks <+: compress (R.stem ++ [R.flag.block i]) := sub
    have initial := record_prefix_of_compress_weight P c raw fine
    exact accepts decider _ (initial.hasDecided decision)
  have hcard := Finset.card_le_card includeAll
  rw [Finset.card_image_of_injective _ labels.injective, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
