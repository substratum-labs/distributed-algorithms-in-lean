import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Fintype.Powerset
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.WeaklySynchronous

namespace DistributedAlgorithms.SharedMemory

/-- A cover by finite prefixes over a finite schedule alphabet has a uniform
bound on the length of a covering prefix. The prefix predicate need not be
monotone. -/
theorem exists_uniform_prefix_bound {Block : Type} [Finite Block]
    (Good : ∀ n : Nat, (Fin n → Block) → Prop)
    (cover : ∀ σ : Nat → Block, ∃ n, Good n (fun i => σ i.val)) :
    ∃ N, ∀ σ : Nat → Block, ∃ n ≤ N, Good n (fun i => σ i.val) := by
  let : TopologicalSpace Block := ⊥
  let : DiscreteTopology Block := ⟨rfl⟩
  let : CompactSpace Block := ⟨(Set.toFinite _).isCompact⟩
  let U (n : Nat) : Set (Nat → Block) :=
    ⋃ p : {p : Fin n → Block // Good n p}, ⋂ i : Fin n, (fun σ => σ i.val) ⁻¹' {p.val i}
  have memU (n : Nat) (σ : Nat → Block) : σ ∈ U n ↔ Good n (fun i => σ i.val) := by
    simp only [U, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨p, hp⟩, h⟩
      simpa only [show (fun i : Fin n => σ i.val) = p from funext h] using hp
    · intro h
      exact ⟨⟨_, h⟩, fun _ => rfl⟩
  have openU (n : Nat) : IsOpen (U n) := by
    exact isOpen_iUnion fun p => isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {p.val i}).preimage (continuous_apply i.val)
  have covered : (Set.univ : Set (Nat → Block)) ⊆ ⋃ n, U n := by
    intro σ _
    obtain ⟨n, hn⟩ := cover σ
    exact Set.mem_iUnion.mpr ⟨n, (memU n σ).mpr hn⟩
  obtain ⟨used, subcover⟩ := isCompact_univ.elim_finite_subcover U openU covered
  refine ⟨used.sup id, ?_⟩
  intro σ
  obtain ⟨n, h⟩ := Set.mem_iUnion.mp (subcover (Set.mem_univ σ))
  obtain ⟨member, inU⟩ := Set.mem_iUnion.mp h
  exact ⟨n, Finset.le_sup (f := id) member, (memU n σ).mp inU⟩

end DistributedAlgorithms.SharedMemory

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

theorem takePrefix_eq_ofFn {n : Nat} (stream : InfBlockSchedule n) (r : Nat) :
    takePrefix stream r = List.ofFn (fun i : Fin r => stream i.val) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [takePrefix, List.ofFn_succ_last, ih]
    rfl

theorem exists_cofinalBlock {n : Nat} (stream : InfBlockSchedule n) :
    ∃ i, CofinalBlock stream i := by
  let chosen : ReadWriteWaitFree.Schedule n :=
    fun k => (stream k).nonempty.choose
  obtain ⟨i, cofinal⟩ := ReadWriteWaitFree.exists_cofinal chosen
  refine ⟨i, ?_⟩
  intro bound
  obtain ⟨r, lower, eq⟩ := cofinal bound
  exact ⟨r, lower, eq ▸ (stream r).nonempty.choose_spec⟩

/-- The number of blocks needed for some published decision can be bounded
uniformly over all infinite schedules once every schedule publishes one. -/
theorem uniform_decision_prefix {n : Nat} {Local Msg Dec : Type}
    (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (cover : ∀ stream : InfBlockSchedule n, ∃ r i v,
      hasDecided (run P c (takePrefix stream r)).record i v) :
    ∃ N, ∀ stream : InfBlockSchedule n, ∃ r ≤ N, ∃ i v,
      hasDecided (run P c (takePrefix stream r)).record i v := by
  let : Finite (Block n) := Finite.of_injective Block.actors fun _ _ h => Block.ext h
  let Good (r : Nat) (blocks : Fin r → Block n) := ∃ i v,
    hasDecided (run P c (List.ofFn blocks)).record i v
  have hcover (stream : InfBlockSchedule n) : ∃ r, Good r (fun i => stream i.val) := by
    simpa only [Good, takePrefix_eq_ofFn] using cover stream
  simpa only [Good, takePrefix_eq_ofFn] using exists_uniform_prefix_bound Good hcover

end DistributedAlgorithms.SharedMemory.WeaklySynchronous

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

variable {n : Nat} {Local Msg Dec : Type}

theorem prefix_decision_of_length_bound (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (N : Nat)
    (bounded : ∀ stream : InfBlockSchedule n, ∃ r ≤ N, ∃ i v,
      hasDecided (run P c (takePrefix stream r)).record i v)
    (fallback : Block n) (blocks : BlockSchedule n) (long : N ≤ blocks.length) :
    ∃ i v, hasDecided (run P c blocks).record i v := by
  let σ (i : Nat) := blocks[i]?.getD fallback
  obtain ⟨r, hr, i, v, decision⟩ := bounded σ
  have hlen : r ≤ blocks.length := hr.trans long
  have takeEq : takePrefix σ r = blocks.take r := by
    rw [takePrefix_eq_ofFn]
    apply List.ext_getElem
    · simp [Nat.min_eq_left hlen]
    · intro j hj hf
      have h : j < blocks.length := by
        simp only [List.length_ofFn] at hj
        exact hj.trans_le hlen
      simp only [List.getElem_ofFn, List.getElem_take]
      simp [σ, List.getElem?_eq_getElem h]
  rw [takeEq] at decision
  refine ⟨i, v, ?_⟩
  obtain ⟨suffix, hSuffix⟩ := List.take_prefix r blocks
  rw [← hSuffix, run_append]
  exact (run_record_prefix P (run P c (blocks.take r)) suffix).hasDecided decision

theorem weight_le_population_times_length (blocks : BlockSchedule n) :
    weight blocks ≤ n * blocks.length := by
  induction blocks with
  | nil => simp
  | cons B rest ih =>
    have size : B.actors.card ≤ n := by
      simpa using (Finset.card_le_univ B.actors)
    change B.actors.card + weight rest ≤ n * (rest.length + 1)
    rw [Nat.mul_succ, Nat.add_comm (n * rest.length)]
    exact Nat.add_le_add size ih

/-- In a schedule past the threshold, stop just after crossing it. At most
one additional round block can contribute to the overshoot. -/
theorem exists_prefix_near_weight (blocks : BlockSchedule n) (threshold : Nat)
    (enough : threshold ≤ weight blocks) :
    ∃ p, p <+: blocks ∧ threshold ≤ weight p ∧ weight p ≤ threshold + n := by
  by_cases hzero : threshold = 0
  · subst threshold
    exact ⟨[], List.nil_prefix, Nat.le_refl 0, by simp⟩
  let Good (r : Nat) := threshold ≤ weight (blocks.take r)
  have existsGood : ∃ r, Good r := ⟨blocks.length, by simpa [Good] using enough⟩
  let r := Nat.find existsGood
  have good : Good r := Nat.find_spec existsGood
  have rle : r ≤ blocks.length := Nat.find_min' existsGood (by simpa [Good] using enough)
  cases he : r with
  | zero =>
    rw [he] at good
    simp [Good] at good
    exact (hzero good).elim
  | succ r₀ =>
    have prevBad : ¬ Good r₀ := Nat.find_min existsGood (by omega)
    have rlt : r₀ < blocks.length := by omega
    have part : weight (blocks.take (r₀ + 1)) =
        weight (blocks.take r₀) + blocks[r₀].actors.card := by
      rw [List.take_succ_eq_append_getElem rlt, weight_append, weight_singleton]
    have size : blocks[r₀].actors.card ≤ n := by
      simpa using (Finset.card_le_univ blocks[r₀].actors)
    have lt : weight (blocks.take r₀) < threshold := Nat.lt_of_not_ge prevBad
    refine ⟨blocks.take r, List.take_prefix _ _, good, ?_⟩
    rw [he, part]
    omega

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
