import DistributedAlgorithms.CrashComplexOrder
import DistributedAlgorithms.CrashComplexAttachment

/-! # Filling cycles after a synchronous crash round

Lynch §7.1.3 and Herlihy, Rajsbaum and Tuttle (DISC 2001), §§2, 4–5.
The carrier here is the downward closure of the full successors of one
fixed predecessor. Each supported cell has its own whole execution witness.
-/
namespace DistributedAlgorithms.CrashComplexFillings
open SetAgreementRounds
open Classical
noncomputable section
variable {n ℓ : Nat} {V L : Type*}

abbrev Vertex (n : Nat) (V : Type*) := Fin n × V × Simplex n V

/-- The graph of the option-valued assignment, one vertex per present identity. -/
def rows (T : Simplex n L) : Finset (Fin n × L) :=
  (ids T).attach.image fun p =>
    (p.val, (T p.val).get (Option.isSome_iff_exists.mpr (mem_ids.mp p.property)))

@[simp] theorem mem_rows {p : Fin n} {a : L} {T : Simplex n L} :
    (p,a) ∈ rows T ↔ T p = some a := by
  constructor
  · intro h
    obtain ⟨⟨q,hq⟩, _, eq⟩ := Finset.mem_image.mp h
    cases eq
    exact (Option.some_get _).symm
  · intro h
    refine Finset.mem_image.mpr ⟨⟨p, mem_ids.mpr ⟨a,h⟩⟩, Finset.mem_attach .., ?_⟩
    simp [h]

@[simp] theorem card_rows (T : Simplex n L) : (rows T).card = (ids T).card := by
  unfold rows
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b eq
  exact Subtype.ext (congrArg Prod.fst eq)

private theorem same_receiver {T : Simplex n L} {r t : Fin n × L}
    (hr : r ∈ rows T) (ht : t ∈ rows T) (eq : r.1 = t.1) : r = t := by
  obtain ⟨p,a⟩ := r
  obtain ⟨q,b⟩ := t
  cases eq
  exact Prod.ext rfl (Option.some.inj ((mem_rows.mp hr).symm.trans (mem_rows.mp ht)))

abbrev facet (S : Simplex n V) (c : Code n) := rows (interpret S c)

private theorem code_at {S : Simplex n V} {c : Code n} (hc : Legal (ids S) ℓ c)
    {r : Vertex n V} (hr : r ∈ facet S c) : c r.1 = some (ids r.2.2) := by
  have eq := congrFun (encode_interpret hc) r.1
  simpa [encode, mem_rows.mp hr] using eq.symm

/-- Every intersection with an earlier output is covered by a shared ridge
or a whole simplex. The witness strictly improves the rank even for a tie. -/
theorem earlier_output {S : Simplex n V} {a b : Code n}
    (ha : Legal (ids S) ℓ a) (hb : Legal (ids S) ℓ b) (ne : a ≠ b)
    (order : rank (ids S) a ≤ rank (ids S) b) :
    ∃ c ∈ codes (ids S) ℓ, rank (ids S) c < rank (ids S) b ∧
      facet S a ∩ facet S b ⊆ facet S b ∩ facet S c ∧
      (facet S b \ facet S c).card ≤ 1 := by
  obtain ⟨p, diff, legal, better⟩ := earlier_update ha hb ne order
  let c := Function.update b p (some (ids S))
  have keep (r : Vertex n V) (hr : r ∈ facet S b) (other : r.1 ≠ p) : r ∈ facet S c := by
    obtain ⟨q,t⟩ := r
    apply mem_rows.mpr
    simpa [c, interpret, Function.update_of_ne other] using mem_rows.mp hr
  refine ⟨c, mem_codes.mpr legal, better, ?_, ?_⟩
  · intro r hr
    obtain ⟨ra,rb⟩ := Finset.mem_inter.mp hr
    refine Finset.mem_inter.mpr ⟨rb, keep r rb ?_⟩
    rintro rfl
    exact diff ((code_at ha ra).trans (code_at hb rb).symm)
  · apply Finset.card_le_one.mpr
    have loc (r) (h : r ∈ facet S b \ facet S c) : r.1 = p :=
      by_contra fun other => (Finset.mem_sdiff.mp h).2 (keep r (Finset.mem_sdiff.mp h).1 other)
    intro r hr t ht
    exact same_receiver (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp ht).1
      ((loc r hr).trans (loc t ht).symm)

/-- Literal support by a single full output, with no cost for omitted vertices. -/
def Supported (ℓ : Nat) (S : Simplex n V) (D : Finset (Vertex n V)) : Prop :=
  ∃ Q, Reachable ℓ S Q ∧ D ⊆ rows Q

private def Carried (S : Simplex n V) (K : Finset (Code n)) (D : Finset (Vertex n V)) :=
  ∃ c ∈ K, D ⊆ facet S c

private theorem supported_iff {S : Simplex n V} {D} :
    Supported ℓ S D ↔ Carried S (codes (ids S) ℓ) D := by
  constructor
  · rintro ⟨Q, r, sub⟩
    obtain ⟨c, hc, rfl⟩ := reachable_iff_code.mp r
    exact ⟨c, hc, sub⟩
  · rintro ⟨c, hc, sub⟩
    exact ⟨_, reachable_interpret (mem_codes.mp hc), sub⟩

private theorem facet_size {S : Simplex n V} {c : Code n} (hc : Legal (ids S) ℓ c) :
    (facet S c).card = (ids c).card := by
  rw [card_rows]
  congr 1
  ext p
  conv_rhs => rw [← encode_interpret hc]
  cases h : interpret S c p <;> simp [ids, encode, h]

/-- A rank-closed finite prefix. Remove any maximal-rank code; all strict
improvements of its predecessors are still in the smaller prefix. -/
private theorem prefix_fills {S : Simplex n V} {s : Nat} (pos : 0 < s)
    (room : s < (ids S).card - ℓ) (K : Finset (Code n))
    (valid : ∀ c ∈ K, Legal (ids S) ℓ c)
    (closed : ∀ b ∈ K, ∀ c ∈ codes (ids S) ℓ, rank (ids S) c < rank (ids S) b → c ∈ K) :
    Fills (Carried S K) s := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases hn : K.Nonempty
    · obtain ⟨b, hb, maximal⟩ := K.exists_max_image (rank (ids S)) hn
      let J := K.erase b
      have better {a c} (ha : a ∈ K) (hc : c ∈ codes (ids S) ℓ)
          (lt : rank (ids S) c < rank (ids S) a) : c ∈ J :=
        Finset.mem_erase.mpr ⟨fun eq => (not_lt_of_ge (maximal a ha)) (eq ▸ lt),
          closed a ha c hc lt⟩
      have prev := ih J (Finset.erase_ssubset hb)
        (fun c hc => valid c (Finset.mem_erase.mp hc).2)
        (fun a ha _ hc lt => better (Finset.mem_erase.mp ha).2 hc lt)
      have eq : Carried S K = fun D => Carried S J D ∨ D ⊆ facet S b := by
        funext D
        apply propext
        constructor
        · rintro ⟨a,ha,sub⟩
          by_cases e : a = b
          · exact Or.inr (e ▸ sub)
          · exact Or.inl ⟨a,Finset.mem_erase.mpr ⟨e, ha⟩,sub⟩
        · rintro (⟨a,ha,sub⟩ | sub)
          · exact ⟨a, (Finset.mem_erase.mp ha).2, sub⟩
          · exact ⟨b, hb, sub⟩
      rw [eq]
      apply attach_simplex (E := Carried S J) (B := facet S b) (s := s) _ pos _ _ prev
      · rintro D T sub ⟨c,hc,parent⟩
        exact ⟨c,hc,sub.trans parent⟩
      · rw [facet_size (valid b hb)]
        have := (valid b hb).cost
        omega
      · rintro D sub ⟨a,ha,old⟩
        obtain ⟨ne, haK⟩ := Finset.mem_erase.mp ha
        obtain ⟨c,hc,lt,keep,one⟩ :=
          earlier_output (valid a haK) (valid b hb) ne (maximal a haK)
        have member := better hb hc lt
        have shared : D ⊆ facet S c := fun _ h =>
          (Finset.mem_inter.mp (keep (Finset.mem_inter.mpr ⟨old h, sub h⟩))).2
        by_cases all : facet S b ⊆ facet S c
        · exact Or.inl ⟨c, member, all⟩
        · obtain ⟨v,hv,absent⟩ := Finset.not_subset.mp all
          refine Or.inr ⟨v,hv, fun h => absent (shared h), c,member, ?_⟩
          intro w hw
          obtain ⟨ne, live⟩ := Finset.mem_erase.mp hw
          by_contra missing
          exact ne (Finset.card_le_one.mp one w (Finset.mem_sdiff.mpr ⟨live,missing⟩)
            v (Finset.mem_sdiff.mpr ⟨hv,absent⟩))
    · intro z hz _
      have empty : z = 0 := by
        apply Finsupp.support_eq_empty.mp
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro D hd
        obtain ⟨c,hc,_⟩ := (hz D hd).2
        exact hn ⟨c,hc⟩
      exact ⟨0, by simp [On], by simp [empty]⟩

/-- Single-predecessor filling in cell cardinalities. -/
theorem fill_cycle {S : Simplex n V} {s : Nat} (pos : 0 < s)
    (room : s < (ids S).card - ℓ) : Fills (Supported ℓ S) s := by
  have eq : Supported ℓ S = Carried S (codes (ids S) ℓ) :=
    funext fun _ => propext supported_iff
  rw [eq]
  exact prefix_fills pos room _ (fun _ hc => mem_codes.mp hc) (fun _ _ _ hc _ => hc)

/-- Nonnegative homological degrees, with an integer survivor bound. -/
theorem fill_cycle_degree {S : Simplex n V} {d : ℤ} (degree : 0 ≤ d)
    (room : d ≤ ((ids S).card : ℤ) - (ℓ : ℤ) - 2) :
    Fills (Supported ℓ S) (d.toNat + 1) :=
  fill_cycle (by omega) (by omega)

/-- The no-new-crash output retains every old process and every old view. -/
def cleanCode (P : Finset (Fin n)) : Code n := fun p => if p ∈ P then some P else none

theorem legal_clean (P : Finset (Fin n)) (ℓ : Nat) : Legal P ℓ (cleanCode P) := by
  have eq : ids (cleanCode P) = P := by
    ext p
    by_cases hp : p ∈ P <;> simp [mem_ids, cleanCode, hp]
  refine ⟨by rw [eq], by simp [eq], ?_⟩
  intro p W row
  by_cases hp : p ∈ P <;> simp [cleanCode, hp] at row
  simp [← row, eq]

/-- Nonemptiness in augmented degree −1 already follows from one present identity. -/
theorem supported_vertex {S : Simplex n V} (present : 0 < (ids S).card) (ℓ : Nat) :
    ∃ v, Supported ℓ S {v} := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp present
  obtain ⟨a, ha⟩ := mem_ids.mp hp
  let c := cleanCode (ids S)
  refine ⟨(p,a,restrictView S (ids S)), interpret S c, reachable_interpret (legal_clean _ _),
    Finset.singleton_subset_iff.mpr (mem_rows.mpr ?_)⟩
  simp [c, interpret, cleanCode, hp, ha]

end
end DistributedAlgorithms.CrashComplexFillings
