import DistributedAlgorithms.IteratedCrashOverlap

/-! # Ordered attachment of successive crash-round images

For the named complete crash rounds of Lynch §7.1.3, order the whole
outcomes from a fixed predecessor by crashes, survivor indices and inbox
omissions. The absorbing-poset argument of Herlihy, Rajsbaum and Tuttle
(DISC 2001, §5.2) motivates the exchange at equal survivor counts. One
neighbor transports all common observations through subsequent rounds.
The multi-round cycle filling uses these neighbors in IteratedCrashFillings.
-/

namespace DistributedAlgorithms.OrderedCrashAttachments

open SetAgreementRounds CrashComplexFillings IteratedCrashOverlap
variable {n ℓ : Nat} {V : Type*} {P : Finset (Fin n)}

/-- Lexicographic key on the finite one-round code space. Distinct codes can tie. -/
def attachmentKey (P : Finset (Fin n)) (c : Code n) : Nat ×ₗ Nat ×ₗ Nat :=
  toLex (P.card - (ids c).card, toLex (∑ p ∈ ids c, p.val, ∑ p, omissions P (c p)))

/-- The common labeled rows persist, at most one row changes in either
direction from B, and C fits within the larger parent size. -/
def AffordableNeighbor [DecidableEq V] (A B C : Simplex n V) : Prop :=
  let X := namedRows A
  let Y := namedRows B
  let Z := namedRows C
  X ∩ Y ⊆ Z ∧ (Y \ Z).card ≤ 1 ∧ (Z \ Y).card ≤ 1 ∧
    (ids C).card ≤ max (ids A).card (ids B).card

instance [DecidableEq V] (A B C : Simplex n V) : Decidable (AffordableNeighbor A B C) := by
  unfold AffordableNeighbor
  infer_instance

/-- Enumerate all strictly earlier affordable neighbors for a distinct
ordered pair from S. The filter compares their full interpreted states. -/
def earlierNeighbors [DecidableEq V] (S : Simplex n V) (ℓ : Nat) (a b : Code n) :
    Finset (Code n) :=
  let key := attachmentKey (ids S)
  if a ≠ b ∧ key a ≤ key b then
    (codes (ids S) ℓ).filter fun c => key c < key b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c)
  else ∅

theorem mem_earlierNeighbors [DecidableEq V] {S : Simplex n V} {a b c : Code n} :
    c ∈ earlierNeighbors S ℓ a b ↔
      a ≠ b ∧ attachmentKey (ids S) a ≤ attachmentKey (ids S) b ∧ Legal (ids S) ℓ c ∧
      attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) := by
  by_cases ne : a = b <;> by_cases le : attachmentKey (ids S) a ≤ attachmentKey (ids S) b <;>
    simp [earlierNeighbors, ne, le, mem_codes]

-- If no A-only index were smaller than a B-only index, the minimum
-- A-only index would strictly separate the two equal-sized differences.
private theorem smaller_exchange {A B : Finset (Fin n)} (ne : A ≠ B) (size : A.card = B.card)
    (score : ∑ p ∈ A, p.val ≤ ∑ p ∈ B, p.val) :
    ∃ p ∈ A \ B, ∃ q ∈ B \ A, p < q := by
  have left : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr fun sub =>
    ne (Finset.eq_of_subset_of_card_le sub size.ge)
  have right : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr fun sub =>
    ne.symm (Finset.eq_of_subset_of_card_le sub size.le)
  have cardA := Finset.card_sdiff_add_card_inter A B
  have cardB := Finset.card_sdiff_add_card_inter B A
  have sumA := Finset.sum_inter_add_sum_sdiff A B Fin.val
  have sumB := Finset.sum_inter_add_sum_sdiff B A Fin.val
  rw [Finset.inter_comm B A] at cardB sumB
  have equal : (A \ B).card = (B \ A).card := by omega
  let p := (A \ B).min' left
  have hp : p ∈ A \ B := Finset.min'_mem _ _
  refine ⟨p, hp, ?_⟩
  by_contra! separated
  have below (q) (hq : q ∈ B \ A) : q.val < p.val := by
    apply lt_of_le_of_ne (separated q hq)
    exact fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ (Finset.mem_sdiff.mp hp).1)
  have lt : ∑ q ∈ B \ A, q.val < ∑ i ∈ A \ B, i.val := calc
    _ < ∑ _q ∈ B \ A, p.val := Finset.sum_lt_sum_of_nonempty right below
    _ = ∑ _i ∈ A \ B, p.val := by simp [equal]
    _ ≤ _ := Finset.sum_le_sum fun i hi => (A \ B).min'_le i hi
  omega

-- Dropping and filling the same receiver changes just its inbox or adds it.
-- Distinct receivers implement a size-preserving exchange.
private def replaceRow (P : Finset (Fin n)) (b : Code n) (drop fill : Fin n) : Code n :=
  Function.update (Function.update b drop none) fill (some P)

private theorem ids_replace (b : Code n) (drop fill : Fin n) :
    ids (replaceRow P b drop fill) = insert fill ((ids b).erase drop) := by
  ext r
  by_cases h : r = fill <;> by_cases g : r = drop <;>
    simp [mem_ids, replaceRow, Function.update, *]

private theorem legal_replace {b : Code n} (hb : Legal P ℓ b) {drop fill : Fin n}
    (old : fill ∈ P) (size : (ids b).card ≤ (ids (replaceRow P b drop fill)).card)
    (heard : ∀ r W, r ≠ drop → r ≠ fill → b r = some W → fill ∈ W) :
    Legal P ℓ (replaceRow P b drop fill) := by
  have sub : ids (replaceRow P b drop fill) ⊆ P := by
    rw [ids_replace]
    exact Finset.insert_subset old ((Finset.erase_subset ..).trans hb.sub)
  refine ⟨sub, (Nat.sub_le_sub_left size _).trans hb.cost, ?_⟩
  intro r W row
  by_cases f : r = fill
  · subst r
    simp [replaceRow] at row
    subst W
    exact ⟨sub, Finset.Subset.rfl⟩
  · by_cases d : r = drop
    · subst r
      simp [replaceRow, f] at row
    · have br : b r = some W := by simpa [replaceRow, f, d] using row
      obtain ⟨lower, upper⟩ := hb.view _ _ br
      rw [ids_replace]
      exact ⟨Finset.insert_subset (heard r W d f br) ((Finset.erase_subset ..).trans lower), upper⟩

private theorem ids_interpret_eq {S : Simplex n V} {c : Code n} (hc : Legal (ids S) ℓ c) :
    ids (interpret S c) = ids c := by
  ext p
  conv_rhs => rw [← encode_interpret hc]
  cases h : interpret S c p <;> simp [ids, encode, h]

private theorem difference_le_one [DecidableEq V] {X Y : Simplex n V} (p : Fin n)
    (keep : ∀ q, q ≠ p → ∀ v, X q = some v → Y q = some v) :
    (namedRows X \ namedRows Y).card ≤ 1 := by
  simp only [namedRows_eq]
  have at_p {q v} (h : (q,v) ∈ rows X \ rows Y) : q = p := by
    obtain ⟨hx, hy⟩ := Finset.mem_sdiff.mp h
    exact by_contra fun ne => hy (mem_rows.mpr (keep q ne v (mem_rows.mp hx)))
  apply Finset.card_le_one.mpr
  rintro ⟨q,v⟩ hv ⟨r,w⟩ hw
  obtain rfl := at_p hv
  obtain rfl := at_p hw
  have a := mem_rows.mp (Finset.mem_sdiff.mp hv).1
  have b := mem_rows.mp (Finset.mem_sdiff.mp hw).1
  rw [Option.some.inj (a.symm.trans b)]

private theorem affordable_replace [DecidableEq V] {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) {drop fill : Fin n}
    (hc : Legal (ids S) ℓ (replaceRow (ids S) b drop fill))
    (diff : a drop ≠ b drop) (fresh : fill = drop ∨ fill ∉ ids b)
    (size : (ids (replaceRow (ids S) b drop fill)).card ≤ max (ids a).card (ids b).card) :
    AffordableNeighbor (interpret S a) (interpret S b) (interpret S (replaceRow (ids S) b drop fill)) := by
  let c := replaceRow (ids S) b drop fill
  have keepB (r) (d : r ≠ drop) (v) (row : interpret S b r = some v) : interpret S c r = some v := by
    have f : r ≠ fill := by
      rintro rfl
      rcases fresh with eq | absent
      · exact d eq
      · obtain ⟨W,hW,_⟩ := Option.bind_eq_some_iff.mp row
        exact absent (mem_ids.mpr ⟨W,hW⟩)
    simpa [interpret, c, replaceRow, f, d] using row
  have keepC (r) (f : r ≠ fill) (v) (row : interpret S c r = some v) : interpret S b r = some v := by
    by_cases d : r = drop
    · subst r
      simp [interpret, c, replaceRow, f] at row
    · simpa [interpret, c, replaceRow, f, d] using row
  refine ⟨?_, difference_le_one drop keepB, difference_le_one fill keepC, ?_⟩
  · simp only [namedRows_eq]
    rintro ⟨r,v⟩ h
    obtain ⟨ra,rb⟩ := Finset.mem_inter.mp h
    apply mem_rows.mpr (keepB r ?_ v (mem_rows.mp rb))
    rintro rfl
    have rowEq := (mem_rows.mp ra).trans (mem_rows.mp rb).symm
    apply diff
    rw [← encode_interpret ha, ← encode_interpret hb]
    exact congrArg (Option.map fun row => ids row.2) rowEq
  · simpa only [ids_interpret_eq ha, ids_interpret_eq hb, ids_interpret_eq hc] using size

-- On identical survivor domains the first two coordinates are fixed. The
-- one-round strict update must then fill a differing nonfull inbox.
private theorem nonfull_of_equal_ids {a b : Code n} (ha : Legal P ℓ a) (hb : Legal P ℓ b)
    (ne : a ≠ b) (order : attachmentKey P a ≤ attachmentKey P b) (same : ids a = ids b) :
    ∃ p W, b p = some W ∧ a p ≠ b p ∧ W ≠ P := by
  have tailOrder := (Prod.Lex.toLex_le_toLex'.mp order).2 (by simp only [same])
  have losses := (Prod.Lex.toLex_le_toLex'.mp tailOrder).2 (by simp only [same])
  have oldOrder : rank P a ≤ rank P b :=
    Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by simp only [same], losses⟩)
  obtain ⟨p, diff, _, strict⟩ := earlier_update ha hb ne oldOrder
  cases br : b p with
  | none =>
    have absent : p ∉ ids a := by simp [same, mem_ids, br]
    cases ar : a p with
    | none => exact (diff (ar.trans br.symm)).elim
    | some W => exact (absent (mem_ids.mpr ⟨W,ar⟩)).elim
  | some W =>
    refine ⟨p, W, br, diff, ?_⟩
    rintro rfl
    rw [← br, Function.update_eq_self] at strict
    exact lt_irrefl _ strict

/-- Every distinct ordered pair has a strictly earlier legal neighbor. Its
rows are compared after interpretation in the original labeled predecessor. -/
theorem earlier_neighbor [DecidableEq V] {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : attachmentKey (ids S) a ≤ attachmentKey (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) := by
  let P := ids S
  by_cases repair : ∃ p W, b p = some W ∧ a p ≠ b p ∧ W ≠ P
  · obtain ⟨p,W,br,diff,small⟩ := repair
    have alive := mem_ids.mpr ⟨W,br⟩
    let c := replaceRow P b p p
    have dom : ids c = ids b := (ids_replace ..).trans (Finset.insert_erase alive)
    have legal : Legal P ℓ c := legal_replace hb (hb.sub alive) (by rw [dom])
      (fun _ _ _ _ row => (hb.view _ _ row).1 alive)
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inl rfl)
      (by rw [dom]; exact le_max_right ..)⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨by simp only [dom], Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by simp only [dom], ?_⟩)⟩
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(hb.view _ _ br).2,small⟩)
    change (∑ r, omissions P (c r)) < ∑ r, omissions P (b r)
    apply Finset.sum_lt_sum
    · intro r _
      by_cases eq : r = p <;> simp [c, replaceRow, eq, omissions, P]
    · refine ⟨p, Finset.mem_univ _, ?_⟩
      simpa [c, replaceRow, br, omissions, P] using Nat.sub_pos_of_lt lt
  have full (r W) (row : b r = some W) (diff : a r ≠ b r) : W = P := by
    by_contra small
    exact repair ⟨r,W,row,diff,small⟩
  have domains : ids a ≠ ids b := fun same =>
    repair (nonfull_of_equal_ids ha hb ne order same)
  -- Every retained inbox already contains the incoming process. Matched
  -- rows hear all A survivors and unmatched B rows hear the whole parent.
  have heard {p} (alive : p ∈ ids a) (r W) (br : b r = some W) : p ∈ W := by
    by_cases eq : a r = b r
    · exact (ha.view r W (eq.trans br)).1 alive
    · exact full r W br eq ▸ ha.sub alive
  have ord := Prod.Lex.toLex_le_toLex'.mp order
  have crashes : P.card - (ids a).card ≤ P.card - (ids b).card := ord.1
  have fitsA : (ids a).card ≤ P.card := Finset.card_le_card ha.sub
  have fitsB : (ids b).card ≤ P.card := Finset.card_le_card hb.sub
  by_cases sizes : (ids a).card = (ids b).card
  · have scores := Prod.Lex.monotone_fst _ _ (ord.2 (by simp only [sizes]))
    obtain ⟨p,hp,q,hq,lt⟩ := smaller_exchange domains sizes scores
    obtain ⟨alive, absent⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨out, missing⟩ := Finset.mem_sdiff.mp hq
    let c := replaceRow P b q p
    have fresh : p ∉ (ids b).erase q := fun h => absent (Finset.mem_of_mem_erase h)
    have size : (ids c).card = (ids b).card := by
      rw [ids_replace, Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one out]
    have legal : Legal P ℓ c := legal_replace hb (ha.sub alive) size.ge
      (fun r W _ _ => heard alive r W)
    have diff : a q ≠ b q := fun eq => missing (mem_ids.mpr (by simpa only [eq] using mem_ids.mp out))
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inr absent)
      (size.le.trans (le_max_right ..))⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    refine .inr ⟨by simp only [size], Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
    change (∑ r ∈ ids c, r.val) < ∑ r ∈ ids b, r.val
    rw [ids_replace, Finset.sum_insert fresh, ← Finset.add_sum_erase (ids b) Fin.val out]
    exact Nat.add_lt_add_right lt _
  · have more : (ids b).card < (ids a).card := by omega
    obtain ⟨p,hp⟩ := Finset.sdiff_nonempty_of_card_lt_card more
    obtain ⟨alive, absent⟩ := Finset.mem_sdiff.mp hp
    let c := replaceRow P b p p
    have size : (ids c).card = (ids b).card + 1 := by
      rw [ids_replace, Finset.erase_eq_of_notMem absent, Finset.card_insert_of_notMem absent]
    have legal : Legal P ℓ c := legal_replace hb (ha.sub alive) (by rw [size]; omega)
      (fun r W _ _ => heard alive r W)
    have diff : a p ≠ b p := fun eq => absent (mem_ids.mpr (by simpa only [← eq] using mem_ids.mp alive))
    refine ⟨c, mem_codes.mpr legal, ?_, affordable_replace ha hb legal diff (.inl rfl)
      (by rw [size]; exact more.trans_le (le_max_left ..))⟩
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact .inl (by change P.card - (ids c).card < P.card - (ids b).card; omega)

/-- A single earlier reachable neighbor transports all common observations
along every nonempty schedule of subsequent rounds. -/
theorem ordered_transport [DecidableEq V] {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : attachmentKey (ids S) a ≤ attachmentKey (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, Reachable ℓ S (interpret S c) ∧
      attachmentKey (ids S) c < attachmentKey (ids S) b ∧
      AffordableNeighbor (interpret S a) (interpret S b) (interpret S c) ∧
      ∀ k tail D, PathSupported (k :: tail) (interpret S a) D →
        PathSupported (k :: tail) (interpret S b) D → PathSupported (k :: tail) (interpret S c) D := by
  obtain ⟨c,hc,better,neighbor⟩ := earlier_neighbor ha hb ne order
  refine ⟨c,hc,reachable_interpret (mem_codes.mp hc),better,neighbor,?_⟩
  intro k tail D left right
  let parents (i : Bool) := if i then interpret S b else interpret S a
  have keep := neighbor.1
  simp only [namedRows_eq] at keep
  apply transport_pathSupported parents false
  · intro p v row
    have both := (intersection_some_iff parents false p v).mp row
    exact mem_rows.mp (keep (Finset.mem_inter.mpr
      ⟨mem_rows.mpr (both false), mem_rows.mpr (both true)⟩))
  · apply neighbor.2.2.2.trans
    exact max_le (Finset.le_sup (f := fun i => (ids (parents i)).card) (Finset.mem_univ false))
      (Finset.le_sup (f := fun i => (ids (parents i)).card) (Finset.mem_univ true))
  · intro i
    cases i
    · exact left
    · exact right

end DistributedAlgorithms.OrderedCrashAttachments
