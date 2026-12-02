import DistributedAlgorithms.IteratedCrashFillings

/-! # Filling cycles over an input palette

In Lynch §7.1.3 a face of the input-value simplex specifies a nonempty
palette. Each observed cell comes from one complete assignment in that
palette and one path of whole crash outcomes. The input complex and the
strategy of gluing its protocol images are due to Herlihy, Rajsbaum and
Tuttle, *A New Synchronous Lower Bound for Set Agreement* (DISC 2001).
Here the conclusion concerns augmented mod-2 chains. Homotopy connectivity
and the choice of incidence-compatible fillings are separate statements.
-/

namespace DistributedAlgorithms.InputCarrierFillings

open SetAgreementRounds CrashComplexFillings CrashImageGluing
open IteratedCrashOverlap IteratedCrashFillings

variable {n : Nat} {V : Type*}

/-- Every input, including that of a process which never sends, belongs to
the palette. All observed named histories share the assignment and the path. -/
def paletteCarrier (bs : List Nat) (A : Finset V) (D : Finset (Fin n × History n bs V)) : Prop :=
  ∃ x : Fin n → V, (∀ p, x p ∈ A) ∧ PathSupported bs (fun p => some (x p)) D

/-- Enlarging the palette preserves the original witnesses. -/
theorem paletteCarrier_mono {bs : List Nat} {A B : Finset V} {D} (sub : A ⊆ B)
    (h : paletteCarrier (n := n) bs A D) : paletteCarrier bs B D := by
  obtain ⟨x, allowed, path⟩ := h
  exact ⟨x, fun p => sub (allowed p), path⟩

section Profiles

-- For the induction each name has its own finite set of choices. An empty
-- set removes that name from the initial assignment.
private def Picks (A : Finset V) : Option V → Prop
  | none => A = ∅
  | some a => a ∈ A

private def Selects (C : Fin n → Finset V) (S : Simplex n V) : Prop :=
  ∀ p, Picks (C p) (S p)

private def profileCarrier (bs : List Nat) (C : Fin n → Finset V)
    (D : Finset (Fin n × History n bs V)) : Prop :=
  ∃ S, Selects C S ∧ PathSupported bs S D

private def present (C : Fin n → Finset V) : Finset (Fin n) :=
  Finset.univ.filter fun p => (C p).Nonempty

private theorem picks_nonempty {A : Finset V} (h : A.Nonempty) {o : Option V} :
    Picks A o ↔ ∃ a ∈ A, o = some a := by
  cases o <;> simp [Picks, h.ne_empty]

private theorem exists_selection (C : Fin n → Finset V) : ∃ S, Selects C S := by
  have slot (p) : ∃ o, Picks (C p) o := by
    rcases (C p).eq_empty_or_nonempty with empty | ⟨a, ha⟩
    · exact ⟨none, empty⟩
    · exact ⟨some a, ha⟩
  exact Classical.axiomOfChoice slot

private theorem ids_selection {C : Fin n → Finset V} {S : Simplex n V} (h : Selects C S) :
    ids S = present C := by
  ext p
  have pick := h p
  cases row : S p with
  | none =>
    have empty : C p = ∅ := by simpa [row, Picks] using pick
    simp [present, ids, row, empty]
  | some a =>
    have mem : a ∈ C p := by simpa [row, Picks] using pick
    have occupied : (C p).Nonempty := ⟨a, mem⟩
    simp [present, ids, row, occupied]

private theorem selects_update_iff {C : Fin n → Finset V} {S : Simplex n V} {p A} :
    Selects (Function.update C p A) S ↔
      Picks A (S p) ∧ ∀ q, q ≠ p → Picks (C q) (S q) := by
  constructor
  · intro h
    exact ⟨by simpa using h p, fun q ne => by simpa [Function.update_of_ne ne] using h q⟩
  · rintro ⟨pick, rest⟩ q
    by_cases eq : q = p
    · subst q
      simpa using pick
    · simpa [Function.update_of_ne eq] using rest q eq

private theorem selects_updated_entry {C : Fin n → Finset V} {S : Simplex n V} {p A o}
    (pick : Picks A o) (rest : ∀ q, q ≠ p → Picks (C q) (S q)) :
    Selects (Function.update C p A) (Function.update S p o) := by
  apply selects_update_iff.mpr
  exact ⟨by simpa using pick, fun q ne => by simpa [Function.update_of_ne ne] using rest q ne⟩

private theorem profile_down (bs : List Nat) (C : Fin n → Finset V) :
    Downward (profileCarrier bs C) := by
  rintro _ _ sub ⟨S, allowed, T, path, seen⟩
  exact ⟨S, allowed, T, path, sub.trans seen⟩

-- The two paths may start from assignments that also differ away from p.
-- Intersect their labeled rows first, then restore the other missing rows
-- of S. Leaving p absent saves one unit of the first budget.
private theorem drop_disagreement [DecidableEq V] {b : Nat} {tail : List Nat}
    {S T : Simplex n V} {p : Fin n} {D} (live : p ∈ ids S) (diff : S p ≠ T p)
    (left : PathSupported (b :: tail) S D) (right : PathSupported (b :: tail) T D) :
    PathSupported ((b-1) :: tail) (Function.update S p none) D := by
  rcases D.eq_empty_or_nonempty with rfl | observed
  · exact pathSupported_empty _ _
  let parents (i : Bool) := if i then T else S
  have each (i) : PathSupported (b :: tail) (parents i) D := by
    cases i <;> assumption
  let I := intersection parents false
  let c := codimension parents false
  have fits : c ≤ b := by
    by_contra! over
    exact observed.ne_empty ((common_pathSupported_iff_empty parents false over).mp each)
  have shared := (common_pathSupported_iff parents false fits).mp each
  have sub : Face I (Function.update S p none) := by
    intro q a row
    have both := (intersection_some_iff parents false q a).mp row
    have ne : q ≠ p := by
      rintro rfl
      exact diff ((both false).trans (both true).symm)
    rw [Function.update_of_ne ne]
    exact both false
  have dom : ids (Function.update S p none) = (ids S).erase p := by
    ext q
    by_cases eq : q = p <;> simp [mem_ids, Function.update, eq]
  have one := Finset.card_erase_add_one live
  have inside := sub.card_le
  have loss : (ids S).card - (ids I).card ≤ c :=
    Finset.le_sup (f := fun i => (ids (parents i)).card - (ids I).card) (Finset.mem_univ false)
  apply pathSupported_extend sub _ shared
  change b - c + ((ids (Function.update S p none)).card - (ids I).card) ≤ b - 1
  rw [dom] at inside ⊢
  omega

-- Extend the residual assignment with an allowed label for p. This new
-- process can crash before sending to anyone in the first round.
private theorem restore_entry {b : Nat} {tail : List Nat} {S : Simplex n V} {p : Fin n} {D}
    (positive : 0 < b) (absent : S p = none) (a : V)
    (h : PathSupported ((b-1) :: tail) S D) :
    PathSupported (b :: tail) (Function.update S p (some a)) D := by
  have sub : Face S (Function.update S p (some a)) := by
    intro q v row
    have ne : q ≠ p := by rintro rfl; simp [absent] at row
    rwa [Function.update_of_ne ne]
  have dom : ids (Function.update S p (some a)) = insert p (ids S) := by
    ext q
    by_cases eq : q = p <;> simp [mem_ids, Function.update, eq]
  have fresh : p ∉ ids S := by simp [mem_ids, absent]
  apply pathSupported_extend sub _ h
  rw [dom, Finset.card_insert_of_notMem fresh]
  omega

-- Splitting the choices at p splits the carrier, since every whole path
-- already has a single initial entry at p.
private theorem profile_union [DecidableEq V] (bs : List Nat) (C : Fin n → Finset V)
    (p : Fin n) {L R : Finset V} (left : L.Nonempty) (right : R.Nonempty)
    (cover : C p = L ∪ R) :
    profileCarrier bs C = fun D =>
      profileCarrier bs (Function.update C p L) D ∨ profileCarrier bs (Function.update C p R) D := by
  have occupied : (C p).Nonempty := cover ▸ left.mono Finset.subset_union_left
  have split (o : Option V) : Picks (C p) o ↔ Picks L o ∨ Picks R o := by
    cases o with
    | none => simp [Picks, occupied.ne_empty, left.ne_empty, right.ne_empty]
    | some a => simp [Picks, cover]
  have choices (S : Simplex n V) : Selects C S ↔
      Selects (Function.update C p L) S ∨ Selects (Function.update C p R) S := by
    have atName := selects_update_iff (C := C) (S := S) (p := p) (A := C p)
    rw [Function.update_eq_self] at atName
    rw [atName, selects_update_iff, selects_update_iff, split, or_and_right]
  funext D
  apply propext
  simp only [profileCarrier, choices, or_and_right, exists_or]

-- Values on opposite sides force a labeled disagreement at p. The rest
-- of either assignment is still a legal choice with p removed.
private theorem profile_overlap [DecidableEq V] {b : Nat} {tail : List Nat} (positive : 0 < b)
    (C : Fin n → Finset V) (p : Fin n) {L R : Finset V} (left : L.Nonempty)
    (right : R.Nonempty) (separate : Disjoint L R) :
    (fun D => profileCarrier (b :: tail) (Function.update C p L) D ∧
      profileCarrier (b :: tail) (Function.update C p R) D) =
      profileCarrier ((b-1) :: tail) (Function.update C p ∅) := by
  funext D
  apply propext
  constructor
  · rintro ⟨⟨S, hS, pathS⟩, T, hT, pathT⟩
    obtain ⟨pick, rest⟩ := selects_update_iff.mp hS
    obtain ⟨a, ha, rowS⟩ := (picks_nonempty left).mp pick
    obtain ⟨v, hv, rowT⟩ := (picks_nonempty right).mp (selects_update_iff.mp hT).1
    have disagree : S p ≠ T p := by
      rw [rowS, rowT, ne_eq, Option.some.injEq]
      exact fun eq => Finset.disjoint_left.mp separate ha (eq ▸ hv)
    exact ⟨Function.update S p none, selects_updated_entry (o := none) rfl rest,
      drop_disagreement (mem_ids.mpr ⟨a, rowS⟩) disagree pathS pathT⟩
  · rintro ⟨S, hS, path⟩
    obtain ⟨pick, rest⟩ := selects_update_iff.mp hS
    have absent : S p = none := by
      cases row : S p <;> simp_all [Picks]
    have extend (A : Finset V) (inh : A.Nonempty) :
        profileCarrier (b :: tail) (Function.update C p A) D := by
      obtain ⟨a, ha⟩ := inh
      exact ⟨Function.update S p (some a), selects_updated_entry (o := some a) ha rest,
        restore_entry positive absent a path⟩
    exact ⟨extend L left, extend R right⟩

private def entryCount (C : Fin n → Finset V) := ∑ p, (C p).card

private theorem entryCount_update_lt (C : Fin n → Finset V) (p : Fin n) {A : Finset V}
    (lt : A.card < (C p).card) : entryCount (Function.update C p A) < entryCount C := by
  apply Finset.sum_lt_sum
  · intro q _
    by_cases eq : q = p
    · subst q
      simpa using lt.le
    · simp [Function.update_of_ne eq]
  · exact ⟨p, Finset.mem_univ _, by simpa using lt⟩

private theorem present_update (C : Fin n → Finset V) (p : Fin n) {A : Finset V}
    (old : (C p).Nonempty) (new : A.Nonempty) : present (Function.update C p A) = present C := by
  ext q
  by_cases eq : q = p <;> simp [present, Function.update, eq, old, new]

private theorem present_drop (C : Fin n → Finset V) (p : Fin n) :
    present (Function.update C p ∅) = (present C).erase p := by
  ext q
  by_cases eq : q = p <;> simp [present, Function.update, eq]

-- With at most one value per name there is just one initial assignment.
private theorem selection_unique {C : Fin n → Finset V} (single : ∀ p, (C p).card ≤ 1)
    {S T : Simplex n V} (hS : Selects C S) (hT : Selects C T) : S = T := by
  funext p
  have l := hS p
  have r := hT p
  cases hs : S p <;> cases ht : T p <;> simp_all [Picks]
  exact Finset.card_le_one_iff.mp (single p) l r

private theorem fills_profile [DecidableEq V] (C : Fin n → Finset V) {b s : Nat} {tail : List Nat}
    (first : s ≤ b) (late : ∀ k ∈ tail, s ≤ k) (room : b + tail.sum + s < (present C).card) :
    Fills (profileCarrier (b :: tail) C) s := by
  induction C using (measure (entryCount (n := n) (V := V))).wf.induction generalizing b s with
  | h C ih =>
    obtain ⟨S, hS⟩ := exists_selection C
    have size : b + tail.sum + s < (ids S).card := by rwa [ids_selection hS]
    -- In augmented degree −1 it suffices to exhibit one supported vertex.
    by_cases zero : s = 0
    · subst s
      obtain ⟨v, hv⟩ := pathSupported_vertex (b :: tail) (S := S) (by omega)
      exact fills_zero_of_vertex (v := v) ⟨S, hS, hv⟩
    by_cases single : ∀ p, (C p).card ≤ 1
    · have fixed : profileCarrier (b :: tail) C = PathSupported (b :: tail) S := by
        funext D
        apply propext
        constructor
        · rintro ⟨T, hT, path⟩
          rwa [selection_unique single hT hS] at path
        · exact fun path => ⟨S, hS, path⟩
      rw [fixed]
      exact fills_pathSupported size late
    push Not at single
    obtain ⟨p, many⟩ := single
    obtain ⟨a, ha, v, hv, diff⟩ := Finset.one_lt_card.mp many
    let R := (C p).erase a
    have occupied : (C p).Nonempty := ⟨a, ha⟩
    have right : R.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨diff.symm, hv⟩⟩
    have cover : C p = {a} ∪ R := by rw [Finset.singleton_union, Finset.insert_erase ha]
    have disjoint : Disjoint {a} R := by simp [R]
    -- Both pieces keep every present name. Each has fewer allowed entries.
    have side (A : Finset V) (inh : A.Nonempty) (lt : A.card < (C p).card) :
        Fills (profileCarrier (b :: tail) (Function.update C p A)) s := by
      apply ih _ (entryCount_update_lt C p lt) first late
      rwa [present_update C p occupied inh]
    rw [profile_union _ C p (Finset.singleton_nonempty a) right cover]
    apply fills_union (s := s) (by omega) (profile_down _ _) (profile_down _ _)
      (side {a} (Finset.singleton_nonempty a) (by simpa using many))
      (side R right (Finset.card_erase_lt_of_mem ha))
    -- The overlap loses one name and one unit of first-round budget.
    -- Gluing asks it to fill cells with one fewer vertex.
    rw [profile_overlap (by omega) C p (Finset.singleton_nonempty a) right disjoint]
    apply ih _ (entryCount_update_lt C p (by simpa using Finset.card_pos.mpr occupied))
      (by omega) (fun k hk => (Nat.sub_le s 1).trans (late k hk))
    have live : p ∈ present C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, occupied⟩
    have one := Finset.card_erase_add_one live
    rw [present_drop]
    omega

end Profiles

/-- For a nonempty palette, every augmented mod-2 cycle of s-vertex cells
bounds in the palette's path carrier. Each round can spend s crashes and
the total scheduled losses leave strictly more than s initial names. -/
theorem fills_palette [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {b s : Nat}
    {tail : List Nat} (first : s ≤ b) (late : ∀ k ∈ tail, s ≤ k) (room : b + tail.sum + s < n) :
    Fills (paletteCarrier (n := n) (b :: tail) A) s := by
  let C := fun _ : Fin n => A
  have full : profileCarrier (b :: tail) C = paletteCarrier (b :: tail) A := by
    funext D
    apply propext
    constructor
    · rintro ⟨S, allowed, path⟩
      choose x hx row using fun p => (picks_nonempty inh).mp (allowed p)
      exact ⟨x, hx, (funext row : S = fun p => some (x p)) ▸ path⟩
    · rintro ⟨x, hx, path⟩
      exact ⟨fun p => some (x p), fun p => hx p, path⟩
  rw [← full]
  apply fills_profile C first late
  simpa [present, C, inh] using room

/-- Constant budget k, positive depth r and cell cardinality s. -/
theorem fills_palette_replicate [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {r k s : Nat}
    (positive : 0 < r) (cells : s ≤ k) (room : r*k + s < n) :
    Fills (paletteCarrier (n := n) (List.replicate r k) A) s := by
  cases r with
  | zero => omega
  | succ r =>
    rw [List.replicate_succ]
    apply fills_palette A inh cells
    · intro b hb
      exact (List.eq_of_mem_replicate hb).symm ▸ cells
    · simpa [List.sum_replicate_nat, Nat.succ_mul, Nat.add_comm k] using room

/-- At positive depth ⌊f/k⌋ the textbook population bound is sufficient
for the room inequality. The cell-size hypothesis is still required. -/
theorem fills_palette_floor [DecidableEq V] (A : Finset V) (inh : A.Nonempty) {f k s : Nat}
    (budget : 0 < k) (positive : 0 < f/k) (cells : s ≤ k) (population : f+k+1 ≤ n) :
    Fills (paletteCarrier (n := n) (List.replicate (f/k) k) A) s := by
  apply fills_palette_replicate A inh positive cells
  have spent : f/k * k ≤ f := (Nat.le_div_iff_mul_le budget).mp le_rfl
  omega

end DistributedAlgorithms.InputCarrierFillings
