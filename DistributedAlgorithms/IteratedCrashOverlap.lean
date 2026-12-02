import DistributedAlgorithms.CrashImageGluing

/-! # Intersections of iterated crash-round images

In Lynch §7.1.3 each survivor remembers its own history and the histories
received on named ports. For the iterated round operator of Herlihy, Rajsbaum
and Tuttle (DISC 2001, §§4–5), observation takes a subface only at the end
of a path of whole rounds. The maximum labeled loss is charged to the first
budget. All later budgets may be prescribed independently.

A common face transports to any predecessor that contains the labeled
intersection and is at most as large as a largest parent. OrderedCrashAttachments uses this transport to choose
earlier replacements, and IteratedCrashFillings uses it to fill cycles.
-/

namespace DistributedAlgorithms.IteratedCrashOverlap

open SetAgreementRounds CrashComplexFillings

universe u
variable {n : Nat} {V : Type u}

/-- The label after these rounds, starting with an old label of type `V`. -/
def History (n : Nat) (bs : List Nat) (V : Type u) : Type u :=
  bs.foldl (fun L _ => L × Simplex n L) V

/-- A path keeps every row of each intermediate outcome as the next parent. -/
def Path : (bs : List Nat) → {V : Type u} → Simplex n V → Simplex n (History n bs V) → Prop
  | [], _, S, T => T = S
  | b :: tail, _, S, T => ∃ Q, Reachable b S Q ∧ Path tail Q T

/-- All observed rows must belong to the endpoint of the same path. -/
def PathSupported (bs : List Nat) (S : Simplex n V) (D : Finset (Fin n × History n bs V)) : Prop :=
  ∃ T, Path bs S T ∧ D ⊆ rows T

theorem pathSupported_nil {S : Simplex n V} {D} : PathSupported [] S D ↔ D ⊆ rows S := by
  constructor
  · rintro ⟨_, rfl, sub⟩
    exact sub
  · exact fun sub => ⟨S, rfl, sub⟩

theorem pathSupported_cons {b : Nat} {tail : List Nat} {S : Simplex n V} {D} :
    PathSupported (b :: tail) S D ↔
      ∃ Q, Reachable b S Q ∧ PathSupported tail Q D := by
  constructor
  · rintro ⟨T, ⟨Q, run, path⟩, sub⟩
    exact ⟨Q, run, T, path, sub⟩
  · rintro ⟨Q, run, T, path, sub⟩
    exact ⟨T, ⟨Q, run, path⟩, sub⟩

theorem pathSupported_singleton {b : Nat} {S : Simplex n V} {D} :
    PathSupported [b] S D ↔ Supported b S D := by
  rw [pathSupported_cons]
  exact ⟨fun ⟨Q, run, h⟩ => ⟨Q, run, pathSupported_nil.mp h⟩,
    fun ⟨Q, run, h⟩ => ⟨Q, run, pathSupported_nil.mpr h⟩⟩

theorem pathSupported_empty (bs : List Nat) (S : Simplex n V) : PathSupported bs S ∅ := by
  induction bs generalizing V with
  | nil => exact pathSupported_nil.mpr (Finset.empty_subset _)
  | cons b tail ih =>
    exact pathSupported_cons.mpr ⟨_, reachable_interpret (legal_clean (ids S) b), ih _⟩

/-- Follow the receiver's own entries back to the beginning of the path. -/
def initialHistory : (bs : List Nat) → {V : Type u} → History n bs V → V
  | [], _, a => a
  | _ :: tail, V, a => (initialHistory tail (V := V × Simplex n V) a).1

theorem Path.initial_row {bs : List Nat} {S : Simplex n V} {T}
    (path : Path bs S T) {p a} (row : T p = some a) :
    S p = some (initialHistory (n := n) bs a) := by
  induction bs generalizing V with
  | nil =>
    obtain rfl : T = S := path
    exact row
  | cons b tail ih =>
    obtain ⟨Q, run, rest⟩ := path
    have own := ih rest row
    exact (image_of_reachable run).face p _ (by simp [survivors, own, initialHistory])

/-- Crash the extra processes before they send in the first round. -/
theorem pathSupported_extend {b k : Nat} {tail : List Nat} {S T : Simplex n V} {D}
    (sub : Face S T) (fits : k + ((ids T).card - (ids S).card) ≤ b)
    (h : PathSupported (k :: tail) S D) : PathSupported (b :: tail) T D := by
  obtain ⟨Q, run, rest⟩ := pathSupported_cons.mp h
  exact pathSupported_cons.mpr ⟨Q, budget_mono fits (extend_predecessor sub run), rest⟩

private theorem ids_survivors (Q : Output n V) : ids (survivors Q) = ids Q := by
  ext p
  cases h : Q p <;> simp [ids, survivors, h]

section Parents

variable {ι : Type*} [Fintype ι] [DecidableEq V] (S : ι → Simplex n V) (i₀ : ι)

private theorem affordable_of_observed {b : Nat} {E : Finset (Vertex n V)}
    (observed : E.Nonempty) (each : ∀ i, Supported b (S i) E) : codimension S i₀ ≤ b := by
  by_contra! over
  exact observed.ne_empty ((CrashImageGluing.common_supported_iff_empty S i₀ over).mp each)

/-- Use the selected outcome of a largest initial parent. This bounds the
cost of extending the next round from the shared rows to the completion. -/
private theorem complete_first {b : Nat} (U : ι → Output n V)
    (run : ∀ i, Reachable b (S i) (U i)) (observed : (rows (intersection U i₀)).Nonempty) :
    codimension S i₀ ≤ b ∧ ∃ Q, Reachable (b - codimension S i₀) (intersection S i₀) Q ∧
      Face (intersection U i₀) Q ∧
      (ids Q).card - (ids (intersection U i₀)).card ≤ codimension U i₀ := by
  let J := intersection U i₀
  have seen (i) : rows J ⊆ rows (U i) := by
    rintro ⟨p,a⟩ h
    exact mem_rows.mpr ((intersection_some_iff U i₀ p a).mp (mem_rows.mp h) i)
  have each (i) : Supported b (S i) (rows J) := ⟨U i, run i, seen i⟩
  have enough := affordable_of_observed S i₀ observed each
  obtain ⟨j, _, largest⟩ := Finset.univ.exists_max_image (fun i => (ids (S i)).card)
    ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨Q, same, sub, runs⟩ := CrashImageGluing.simultaneous_completion_of_witness S i₀
    observed each j (fun i => largest i (Finset.mem_univ _)) (run j) (seen j)
  refine ⟨enough, Q, (common_successor_iff S i₀ b Q enough).mp runs,
    fun p a h => mem_rows.mp (sub (mem_rows.mpr h)), ?_⟩
  rw [← ids_survivors Q, same, ids_survivors]
  exact Finset.le_sup (f := fun i => (ids (U i)).card - (ids J).card) (Finset.mem_univ j)

private theorem residual_of_nonempty (tail : List Nat) {b : Nat} {D}
    (observed : D.Nonempty) (each : ∀ i, PathSupported (b :: tail) (S i) D) :
    codimension S i₀ ≤ b ∧ PathSupported ((b - codimension S i₀) :: tail) (intersection S i₀) D := by
  induction tail generalizing V b with
  | nil =>
    have one i := pathSupported_singleton.mp (each i)
    have enough := affordable_of_observed S i₀ observed one
    exact ⟨enough, pathSupported_singleton.mpr ((CrashImageGluing.common_supported_iff S i₀ enough).mp one)⟩
  | cons k tail ih =>
    choose U run later using fun i => pathSupported_cons.mp (each i)
    -- A single observed receiver remembers the same first-round row in every path.
    have shared : (rows (intersection U i₀)).Nonempty := by
      obtain ⟨⟨p,a⟩, ha⟩ := observed
      refine ⟨(p, initialHistory (n := n) (k :: tail) a), mem_rows.mpr
        ((intersection_some_iff U i₀ p _).mpr fun i => ?_)⟩
      obtain ⟨T, path, sub⟩ := later i
      exact path.initial_row (mem_rows.mp (sub ha))
    obtain ⟨fits, Q, first, sub, cost⟩ := complete_first S i₀ U run shared
    obtain ⟨affordable, rest⟩ := ih (S := U) (b := k) observed later
    exact ⟨fits, pathSupported_cons.mpr ⟨Q, first, pathSupported_extend sub (by omega) rest⟩⟩

/-- Exact intersection for a positive number of rounds with prescribed
budgets. Every parent may witness the observed face by a different path. -/
theorem common_pathSupported_iff {b : Nat} {tail : List Nat} {D}
    (enough : codimension S i₀ ≤ b) :
    (∀ i, PathSupported (b :: tail) (S i) D) ↔
      PathSupported ((b - codimension S i₀) :: tail) (intersection S i₀) D := by
  constructor
  · intro each
    rcases D.eq_empty_or_nonempty with rfl | observed
    · exact pathSupported_empty _ _
    · exact (residual_of_nonempty S i₀ tail observed each).2
  · intro h i
    obtain ⟨Q, run, rest⟩ := pathSupported_cons.mp h
    exact pathSupported_cons.mpr ⟨Q, (common_successor_iff S i₀ b Q enough).mpr run i, rest⟩

/-- When the initial loss exceeds the first budget, only the empty observed
face is common, even if later rounds can crash every remaining process. -/
theorem common_pathSupported_iff_empty {b : Nat} {tail : List Nat} {D}
    (over : b < codimension S i₀) : (∀ i, PathSupported (b :: tail) (S i) D) ↔ D = ∅ := by
  constructor
  · intro each
    by_contra ne
    exact Nat.not_le_of_gt over (residual_of_nonempty S i₀ tail
      (Finset.nonempty_iff_ne_empty.mpr ne) each).1
  · rintro rfl i
    exact pathSupported_empty _ _

/-- Transport a common observation to a predecessor containing the labeled
intersection and having at most the size of a largest initial parent. -/
theorem transport_pathSupported {b : Nat} {tail : List Nat} {D} {T : Simplex n V}
    (sub : Face (intersection S i₀) T)
    (size : (ids T).card ≤ Finset.univ.sup fun i => (ids (S i)).card)
    (each : ∀ i, PathSupported (b :: tail) (S i) D) : PathSupported (b :: tail) T D := by
  rcases D.eq_empty_or_nonempty with rfl | observed
  · exact pathSupported_empty _ _
  obtain ⟨fits, rest⟩ := residual_of_nonempty S i₀ tail observed each
  obtain ⟨j, _, largest⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => (ids (S i)).card)
  rw [largest] at size
  have loss : (ids (S j)).card - (ids (intersection S i₀)).card ≤ codimension S i₀ :=
    Finset.le_sup (f := fun i => (ids (S i)).card - (ids (intersection S i₀)).card)
      (Finset.mem_univ j)
  exact pathSupported_extend (k := b - codimension S i₀) sub (by omega) rest

end Parents

section Enumeration

instance historyDecidableEq : (bs : List Nat) → {V : Type u} → [DecidableEq V] →
    DecidableEq (History n bs V)
  | [], V, _ => inferInstanceAs (DecidableEq V)
  | _ :: tail, V, _ => historyDecidableEq tail (V := V × Simplex n V)

/-- Executable graph of a named assignment. -/
def namedRows [DecidableEq V] (T : Simplex n V) : Finset (Fin n × V) :=
  Finset.univ.biUnion fun p => ((T p).map (p, ·)).toFinset

theorem namedRows_eq [DecidableEq V] (T : Simplex n V) : namedRows T = rows T := by
  ext ⟨p,a⟩
  simp [namedRows, Option.map_eq_some_iff]

/-- Enumerate full receiver assignments, carrying the whole interpreted
output into the recursion. Only the endpoint contributes its powerset. -/
def observedFaces : (bs : List Nat) → {V : Type u} → [DecidableEq V] →
    Simplex n V → Finset (Finset (Fin n × History n bs V))
  | [], _, _, S => (namedRows S).powerset
  | b :: tail, _, _, S =>
    (codes (ids S) b).biUnion fun c => observedFaces tail (interpret S c)

/-- The executable enumerator is both sound and complete for whole paths. -/
theorem mem_observedFaces [DecidableEq V] (bs : List Nat) (S : Simplex n V) (D) :
    D ∈ observedFaces bs S ↔ PathSupported bs S D := by
  induction bs generalizing V with
  | nil =>
    change Finset (Fin n × V) at D
    change D ∈ (namedRows S).powerset ↔ _
    rw [Finset.mem_powerset, namedRows_eq]
    exact pathSupported_nil.symm
  | cons b tail ih =>
    rw [pathSupported_cons]
    change Finset (Fin n × History n tail (V × Simplex n V)) at D
    simp only [observedFaces]
    apply Finset.mem_biUnion.trans
    constructor
    · rintro ⟨c, legal, h⟩
      exact ⟨_, reachable_interpret (mem_codes.mp legal), (ih _ _).mp h⟩
    · rintro ⟨Q, run, h⟩
      obtain ⟨c, legal, rfl⟩ := reachable_iff_code.mp run
      exact ⟨c, legal, (ih _ _).mpr h⟩

end Enumeration

end DistributedAlgorithms.IteratedCrashOverlap
