import DistributedAlgorithms.OrderedCrashAttachments

/-! # Filling cycles across successive crash rounds

In the named complete synchronous model of Lynch §7.1.3, each cell is
observed at the end of a path of whole legal rounds. We use the absorbing-poset
construction of Herlihy, Rajsbaum and Tuttle (DISC 2001, §5.2) via
`ordered_transport` to glue these path images. The result fills augmented
mod-2 cycles for one fixed predecessor and a prescribed nonempty schedule.
-/

namespace DistributedAlgorithms.IteratedCrashFillings

open SetAgreementRounds CrashComplexFillings CrashImageGluing IteratedCrashOverlap
open OrderedCrashAttachments

variable {n : Nat} {V : Type*}

/-- Even at augmented degree −1 there is an actual observed vertex. Follow
a nonempty one-round outcome at every step. -/
theorem pathSupported_vertex (bs : List Nat) {S : Simplex n V} (present : 0 < (ids S).card) :
    ∃ v, PathSupported bs S {v} := by
  induction bs generalizing V with
  | nil =>
    obtain ⟨p, hp⟩ := Finset.card_pos.mp present
    obtain ⟨a, ha⟩ := mem_ids.mp hp
    exact ⟨(p, a), pathSupported_nil.mpr (Finset.singleton_subset_iff.mpr (mem_rows.mpr ha))⟩
  | cons b tail ih =>
    obtain ⟨⟨p,a⟩, Q, run, sub⟩ := supported_vertex present b
    have row := mem_rows.mp (Finset.singleton_subset_iff.mp sub)
    obtain ⟨v, hv⟩ := ih (S := Q) (Finset.card_pos.mpr ⟨p, mem_ids.mpr ⟨a, row⟩⟩)
    exact ⟨v, pathSupported_cons.mpr ⟨Q, run, hv⟩⟩

private theorem path_down (bs : List Nat) (S : Simplex n V) : Downward (PathSupported bs S) :=
  fun sub ⟨T, path, cell⟩ => ⟨T, path, sub.trans cell⟩

/-- Index the attaching image by `none` and its neighbors by `some i`.
Each parent loses at most one row per neighbor. For parent `some j`,
charge its rows outside the center to index `j`. Every other missing row
lies in the center and can be charged to an index different from `j`. -/
private theorem neighbor_codimension {ι : Type*} [Fintype ι] [DecidableEq V]
    (T : Option ι → Simplex n V)
    (outward : ∀ i, (rows (T none) \ rows (T (some i))).card ≤ 1)
    (inward : ∀ i, (rows (T (some i)) \ rows (T none)).card ≤ 1) :
    codimension T none ≤ Fintype.card ι := by
  classical
  let I := rows (intersection T none)
  let missing (i : ι) := rows (T none) \ rows (T (some i))
  have common {x : Fin n × V} (center : x ∈ rows (T none))
      (neighbors : ∀ i, x ∈ rows (T (some i))) : x ∈ I := by
    obtain ⟨p,a⟩ := x
    apply mem_rows.mpr ((intersection_some_iff T none p a).mpr ?_)
    intro i
    cases i with
    | none => exact mem_rows.mp center
    | some j => exact mem_rows.mp (neighbors j)
  have count (K : Finset ι) : (K.biUnion missing).card ≤ K.card := calc
    _ ≤ ∑ i ∈ K, (missing i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ K, 1 := Finset.sum_le_sum fun i _ => outward i
    _ = _ := by simp
  apply Finset.sup_le
  intro i _
  have sub : I ⊆ rows (T i) := by
    rintro ⟨p,a⟩ h
    exact mem_rows.mpr ((intersection_some_iff T none p a).mp (mem_rows.mp h) i)
  rw [← card_rows, ← card_rows (intersection T none), ← Finset.card_sdiff_of_subset sub]
  cases i with
  | none =>
    apply (Finset.card_le_card (t := Finset.univ.biUnion missing) ?_).trans (count _)
    intro x hx
    obtain ⟨center, absent⟩ := Finset.mem_sdiff.mp hx
    by_contra outside
    apply absent (common center fun j => ?_)
    by_contra lost
    exact outside (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨center,lost⟩⟩)
  | some j =>
    let K := Finset.univ.erase j
    have cover : rows (T (some j)) \ I ⊆ (rows (T (some j)) \ rows (T none)) ∪ K.biUnion missing := by
      intro x hx
      obtain ⟨own, absent⟩ := Finset.mem_sdiff.mp hx
      by_cases center : x ∈ rows (T none)
      · apply Finset.mem_union_right
        by_contra outside
        apply absent (common center fun k => ?_)
        by_cases same : k = j
        · exact same ▸ own
        · by_contra lost
          exact outside (Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩,
            Finset.mem_sdiff.mpr ⟨center,lost⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨own,center⟩)
    have size : K.card + 1 = Fintype.card ι := Finset.card_erase_add_one (Finset.mem_univ j)
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    have := count K
    have := inward j
    omega

/-- The induction hypothesis is used on the same remaining rounds, both
from a whole first outcome and from the intersection after charging its loss. -/
private abbrev ShorterFill (n : Nat) (L : Type*) [DecidableEq L] (tail : List Nat) (s : Nat) :=
  ∀ (T : Simplex n L) (budget cellSize : Nat), cellSize ≤ s →
    budget + tail.sum + cellSize < (ids T).card → Fills (PathSupported (budget :: tail) T) cellSize

private theorem fills_neighbor_intersection {ι : Type*} [DecidableEq V]
    (B : Simplex n V) (C : ι → Simplex n V) (J : Finset ι)
    {k s : Nat} {tail : List Nat} (nonempty : J.Nonempty) (small : J.card ≤ s) (late : s ≤ k)
    (room : k + tail.sum + s < (ids B).card)
    (near : ∀ i ∈ J, (rows B \ rows (C i)).card ≤ 1 ∧ (rows (C i) \ rows B).card ≤ 1)
    (shorter : ShorterFill n V tail s) :
    Fills (coverIntersection J fun i D =>
      PathSupported (k :: tail) B D ∧ PathSupported (k :: tail) (C i) D) (s - J.card) := by
  let T (i : Option J) : Simplex n V := i.elim B fun j => C j.val
  let I := intersection T none
  let c := codimension T none
  have loss : c ≤ J.card := by
    simpa only [Fintype.card_coe] using neighbor_codimension T
      (fun i => (near i.val i.property).1) (fun i => (near i.val i.property).2)
  have paid : c ≤ k := loss.trans (small.trans late)
  have eq : (coverIntersection J fun i D =>
      PathSupported (k :: tail) B D ∧ PathSupported (k :: tail) (C i) D) =
      PathSupported ((k-c) :: tail) I := by
    funext D
    apply propext
    rw [← common_pathSupported_iff T none paid]
    obtain ⟨j,hj⟩ := nonempty
    constructor
    · intro all i
      cases i with
      | none => exact (all j hj).1
      | some a => exact (all a a.property).2
    · intro all a ha
      exact ⟨all none, all (some ⟨a,ha⟩)⟩
  rw [eq]
  -- After paying the loss, the residual survivor bound is still the largest
  -- parent population minus k. The attaching parent B already supplies room.
  have count : (ids I).card - (k - c) = (Finset.univ.sup fun i => (ids (T i)).card) - k :=
    residual_survivor_count T none paid
  have bound : (ids B).card ≤ Finset.univ.sup (fun i => (ids (T i)).card) :=
    Finset.le_sup (f := fun i => (ids (T i)).card) (Finset.mem_univ none)
  exact shorter I (k-c) (s-J.card) (Nat.sub_le ..) (by omega)

private theorem outcome_room {S : Simplex n V} {h r : Nat} {c : Code n}
    (legal : Legal (ids S) h c) (room : h + r < (ids S).card) :
    r < (ids (interpret S c)).card := by
  have cost := (image_of_reachable (reachable_interpret (S := S) legal)).budget
  have eq : ids (survivors (interpret S c)) = ids (interpret S c) := by
    ext p
    cases row : interpret S c p <;> simp [ids, survivors, row]
  rw [eq] at cost
  omega

/-- Remove a maximal key to induct over nondecreasing attachment order.
All strictly better legal codes are retained, regardless of how ties at
the maximum are broken. -/
private theorem fills_prefix [DecidableEq V] {S : Simplex n V} {h k s : Nat} {tail : List Nat}
    (pos : 0 < s) (late : s ≤ k) (room : h + (k + tail.sum) + s < (ids S).card)
    (shorter : ShorterFill n (V × Simplex n V) tail s)
    (K : Finset (Code n)) (inhabited : K.Nonempty) (legal : K ⊆ codes (ids S) h)
    (closed : ∀ b ∈ K, ∀ c ∈ codes (ids S) h, attachmentKey (ids S) c < attachmentKey (ids S) b →
      c ∈ K) :
    Fills (coverUnion K fun c => PathSupported (k :: tail) (interpret S c)) s := by
  classical
  let E (c : Code n) := PathSupported (k :: tail) (interpret S c)
  change Fills (coverUnion K E) s
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    obtain ⟨b,hb,maximal⟩ := K.exists_max_image (attachmentKey (ids S)) inhabited
    let J := K.erase b
    have better {a c} (ha : a ∈ K) (hc : c ∈ codes (ids S) h)
        (lt : attachmentKey (ids S) c < attachmentKey (ids S) a) : c ∈ J :=
      Finset.mem_erase.mpr ⟨fun eq => (not_lt_of_ge (maximal a ha)) (eq ▸ lt), closed a ha c hc lt⟩
    have split : coverUnion K E = fun D => coverUnion J E D ∨ E b D := by
      funext D
      apply propext
      constructor
      · rintro ⟨a,ha,face⟩
        by_cases eq : a = b
        · exact Or.inr (eq ▸ face)
        · exact Or.inl ⟨a, Finset.mem_erase.mpr ⟨eq,ha⟩, face⟩
      · rintro (⟨a,ha,face⟩ | face)
        · exact ⟨a, (Finset.mem_erase.mp ha).2, face⟩
        · exact ⟨b, hb, face⟩
    have hbLegal := mem_codes.mp (legal hb)
    have size : k + tail.sum + s < (ids (interpret S b)).card := outcome_room hbLegal (by omega)
    have right : Fills (E b) s := shorter _ k s le_rfl size
    rw [split]
    by_cases empty : J = ∅
    · simpa [empty, coverUnion] using right
    have prev := ih J (Finset.erase_ssubset hb) (Finset.nonempty_iff_ne_empty.mpr empty)
      (fun _ ha => legal (Finset.mem_erase.mp ha).2)
      (fun _ ha _ hc lt => better (Finset.mem_erase.mp ha).2 hc lt)
    have down (c) : Downward (E c) := path_down _ _
    apply fills_union pos (fun sub ⟨c,hc,face⟩ => ⟨c,hc,down c sub face⟩) (down b) prev right

    -- Filter the earlier prefix by the two directed differences of labeled rows.
    let near (c : Code n) := (facet S b \ facet S c).card ≤ 1 ∧ (facet S c \ facet S b).card ≤ 1
    let N := J.filter near
    let H (c : Code n) := fun D => E b D ∧ E c D
    have transport {a} (ha : a ∈ J) : ∃ c ∈ N, ∀ D, E a D → E b D → E c D := by
      obtain ⟨ne,haK⟩ := Finset.mem_erase.mp ha
      obtain ⟨c,hc,_,lt,neighbor,carry⟩ := ordered_transport (S := S)
        (mem_codes.mp (legal haK)) hbLegal ne (maximal a haK)
      have close : near c := by
        simpa only [near, namedRows_eq] using And.intro neighbor.2.1 neighbor.2.2.1
      exact ⟨c, Finset.mem_filter.mpr ⟨better hb hc lt, close⟩, carry k tail⟩
    have eq : (fun D => coverUnion J E D ∧ E b D) = coverUnion N H := by
      funext D
      apply propext
      constructor
      · rintro ⟨⟨a,ha,old⟩,new⟩
        obtain ⟨c,hc,carry⟩ := transport ha
        exact ⟨c, hc, new, carry D old new⟩
      · rintro ⟨c,hc,new,other⟩
        exact ⟨⟨c, (Finset.mem_filter.mp hc).1, other⟩, new⟩
    rw [eq]
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨c,hc,_⟩ := transport ha
    apply fills_finite_union N H (s-1) ⟨c,hc⟩
      (fun i _ _ _ sub face => ⟨down b sub face.1, down i sub face.2⟩)
    intro L sub nonempty small
    have cardLimit : s - 1 + 1 = s := by omega
    rw [cardLimit] at small ⊢
    exact fills_neighbor_intersection (interpret S b) (interpret S) L nonempty small late size
      (fun i hi => (Finset.mem_filter.mp (sub hi)).2) shorter

/-- Every augmented mod-2 cycle of `s`-vertex cells fills in the actual
path support. The first round has arbitrary budget. Each later round
must afford `s`, and the total budgets plus `s` must be strictly below
the initial population. -/
theorem fills_pathSupported [DecidableEq V] {S : Simplex n V} {h s : Nat} {tail : List Nat}
    (room : h + tail.sum + s < (ids S).card) (late : ∀ b ∈ tail, s ≤ b) :
    Fills (PathSupported (h :: tail) S) s := by
  induction tail generalizing V h s with
  | nil =>
    have eq : PathSupported [h] S = Supported h S := funext fun _ => propext pathSupported_singleton
    rw [eq]
    simp only [List.sum_nil, Nat.add_zero] at room
    exact fills_supported (by omega)
  | cons k tail ih =>
    cases s with
    | zero =>
      obtain ⟨v,hv⟩ := pathSupported_vertex (h :: k :: tail) (S := S) (by omega)
      exact fills_zero_of_vertex hv
    | succ d =>
      let K := codes (ids S) h
      have eq : PathSupported (h :: k :: tail) S =
          coverUnion K (fun c => PathSupported (k :: tail) (interpret S c)) := by
        funext D
        apply propext
        rw [pathSupported_cons]
        constructor
        · rintro ⟨Q,run,face⟩
          obtain ⟨c,hc,rfl⟩ := reachable_iff_code.mp run
          exact ⟨c,hc,face⟩
        · rintro ⟨c,hc,face⟩
          exact ⟨_, reachable_interpret (mem_codes.mp hc), face⟩
      rw [eq]
      apply fills_prefix (Nat.succ_pos d) (late k (by simp)) (by simpa using room) ?_ K
        ⟨_, mem_codes.mpr (legal_clean (ids S) h)⟩ (fun _ hc => hc) (fun _ _ _ hc _ => hc)
      intro T b cellSize le enough
      exact ih enough fun a ha => le.trans (late a (List.mem_cons_of_mem _ ha))

/-- For a positive number of rounds with constant budget `k`, the total
budget is `r*k`. Cell cardinality `s` corresponds to augmented degree `s−1`. -/
theorem fills_pathSupported_replicate [DecidableEq V] {S : Simplex n V} {r k s : Nat}
    (positive : 0 < r) (late : s ≤ k) (room : r*k + s < (ids S).card) :
    Fills (PathSupported (List.replicate r k) S) s := by
  cases r with
  | zero => omega
  | succ r =>
    rw [List.replicate_succ]
    apply fills_pathSupported
    · simpa [List.sum_replicate_nat, Nat.succ_mul, Nat.add_comm k] using room
    · intro b hb
      exact (List.eq_of_mem_replicate hb).symm ▸ late

end DistributedAlgorithms.IteratedCrashFillings
