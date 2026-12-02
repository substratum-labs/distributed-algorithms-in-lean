import DistributedAlgorithms.ByzantineConnectivity
import DistributedAlgorithms.PathTransmission
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-! The graph-to-route-certificate bridge for §6.5.

Boolean vertex cuts and the book's walks (including waits and self-hops)
correspond to connectivity of induced simple graphs. The imported finite
Menger theorem then supplies route supports for the existing relay. Choosing
that family is noncomputable; no executable general path finder or complete
consensus simulation is claimed here. -/
namespace DistributedAlgorithms.VertexConnectivity

open ByzantineConnectivity

universe u
variable {n f : Nat}

/-- Only distinct true Boolean edges enter the simple graph. -/
def graph (E : Adjacency n) (symmetric : Symmetric E) : SimpleGraph (Fin n) where
  Adj p q := p ≠ q ∧ E p q = true
  symm := ⟨fun p q h => ⟨h.1.symm, (symmetric q p).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem graph_adj (E : Adjacency n) (hs : Symmetric E) (p q : Fin n) :
    (graph E hs).Adj p q ↔ p ≠ q ∧ E p q = true := Iff.rfl

/-- An executable finite set with exactly the book's enumerated cut members. -/
def cutFinset (cut : Fin n → Bool) : Finset (Fin n) := (cutMembers cut).toFinset

@[simp] theorem mem_cutFinset (cut : Fin n → Bool) (p : Fin n) :
    p ∈ cutFinset cut ↔ cut p = true := by simp [cutFinset]

theorem cutSize_eq_card (cut : Fin n → Bool) : cutSize cut = (cutFinset cut).card :=
  (List.toFinset_card_of_nodup (cutMembers_nodup cut)).symm

/-- The Boolean membership mask of a finite cut. -/
def cutMask (X : Finset (Fin n)) : Fin n → Bool := fun p => decide (p ∈ X)

@[simp] theorem cutFinset_cutMask (X : Finset (Fin n)) : cutFinset (cutMask X) = X := by
  ext p
  simp [cutMask]

@[simp] theorem cutSize_cutMask (X : Finset (Fin n)) : cutSize (cutMask X) = X.card := by
  rw [cutSize_eq_card, cutFinset_cutMask]

/-- Survivor subtypes carry the endpoint guards explicitly. -/
def survivors (cut : Fin n → Bool) : Set (Fin n) := {p | cut p = false}

theorem survivors_eq_compl (cut : Fin n → Bool) :
    survivors cut = (cutFinset cut : Set (Fin n))ᶜ := by
  ext p
  simp [survivors]

theorem survivors_cutMask (X : Finset (Fin n)) :
    survivors (cutMask X) = (X : Set (Fin n))ᶜ := by
  rw [survivors_eq_compl, cutFinset_cutMask]

/-- Erase waits and diagonal hops; all remaining hops are induced graph edges. -/
theorem walk_reachable (E : Adjacency n) (hs : Symmetric E) (cut : Fin n → Bool)
    (a : Fin n) (ha : cut a = false) {t : Nat} {b : Fin n}
    (walk : Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b)
    (hb : cut b = false) :
    ((graph E hs).induce (survivors cut)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction walk with
  | seed b h =>
      have hba : b = a := by simpa using h
      subst b
      exact .rfl
  | wait _ ih => exact ih hb
  | @hop t p q walk edge ih =>
      have hp := walk_outside E cut a ha walk
      by_cases hpq : p = q
      · subst q
        exact ih hp
      · have hedge : E p q = true := by
          simp only [cutEdges, Bool.and_eq_true] at edge
          exact edge.2
        exact (ih hp).trans (SimpleGraph.Adj.reachable (show
          ((graph E hs).induce (survivors cut)).Adj ⟨p, hp⟩ ⟨q, hb⟩ from ⟨hpq, hedge⟩))

/-- Conversely, each genuine graph hop gives a book hop at surviving vertices. -/
theorem reachable_of_graph_walk (E : Adjacency n) (hs : Symmetric E)
    (cut : Fin n → Bool) {a b : survivors cut}
    (walk : ((graph E hs).induce (survivors cut)).Walk a b) :
    Reachable E cut a.val b.val := by
  induction walk using SimpleGraph.Walk.concatRec with
  | Hnil => exact reachable_self E cut _
  | @Hconcat a p q walk edge ih =>
      exact reachable_step E cut a.val a.property ih q.property edge.2

/-- Reachability correspondence with both endpoints explicitly surviving. -/
theorem reachable_iff_induce (E : Adjacency n) (hs : Symmetric E)
    (cut : Fin n → Bool) (a b : Fin n) (ha : cut a = false) (hb : cut b = false) :
    Reachable E cut a b ↔
      ((graph E hs).induce (survivors cut)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨t, walk⟩
    exact walk_reachable E hs cut a ha walk hb
  · rintro ⟨walk⟩
    exact reachable_of_graph_walk E hs cut walk

/-- Complete representation equivalence, including cardinality and the
nonempty induced remainder. In particular it is false for n = 0 and n = 1. -/
theorem robustConnectivity_iff_isVertexConnected (E : Adjacency n)
    (hs : Symmetric E) (k : Nat) :
    RobustConnectivity E k ↔ (graph E hs).IsVertexConnected (k + 1) := by
  classical
  constructor
  · rintro ⟨hsize, hreach⟩
    have hcard : ((k + 1 : Nat) : ℕ∞) < ENat.card (Fin n) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show k + 1 < n by omega)
    refine ⟨hcard, fun X hX => ?_⟩
    let T := X.toFinset
    have hTX : (T : Set (Fin n)) = X := Set.coe_toFinset X
    have hTcard : T.card ≤ k := by
      have h : (T.card : ℕ∞) < (k + 1 : Nat) := by
        simpa [← Set.encard_coe_eq_coe_finsetCard, hTX] using hX
      have : T.card < k + 1 := by exact_mod_cast h
      omega
    have hne : Xᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff]
      intro huniv
      have h := huniv ▸ hX
      rw [Set.encard_univ] at h
      exact (lt_irrefl _) (lt_trans h hcard)
    have hsurv : survivors (cutMask T) = Xᶜ := by rw [survivors_cutMask, hTX]
    have hc : ((graph E hs).induce (survivors (cutMask T))).Connected := by
      refine { preconnected := ?_, nonempty := ?_ }
      · intro a b
        exact (reachable_iff_induce E hs _ a.val b.val a.property b.property).mp
          (hreach _ (by simpa using hTcard) _ _ a.property b.property)
      · rw [hsurv]
        exact hne.to_subtype
    rw [hsurv] at hc
    exact hc
  · intro h
    have hcard : k + 1 < n := by
      have hc := h.1
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hc
      exact_mod_cast hc
    refine ⟨by omega, fun cut hcut a b ha hb => ?_⟩
    have hc := h.2 (cutFinset cut : Set (Fin n)) (by
      rw [Set.encard_coe_eq_coe_finsetCard]
      have : (cutFinset cut).card < k + 1 := by rw [← cutSize_eq_card]; omega
      exact_mod_cast this)
    rw [← survivors_eq_compl] at hc
    exact (reachable_iff_induce E hs cut a b ha hb).mpr
      (hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩)

/-- Altering Boolean diagonal entries does not alter the simple graph. -/
theorem graph_eq_of_offDiagonal (E F : Adjacency n) (hs : Symmetric E) (ht : Symmetric F)
    (same : ∀ p q, p ≠ q → E p q = F p q) : graph E hs = graph F ht := by
  ext p q
  by_cases hpq : p = q
  · subst q
    simp
  · simp [hpq, same p q hpq]

theorem robustConnectivity_congr (E F : Adjacency n) (hs : Symmetric E) (ht : Symmetric F)
    (same : ∀ p q, p ≠ q → E p q = F p q) (k : Nat) :
    RobustConnectivity E k ↔ RobustConnectivity F k := by
  rw [robustConnectivity_iff_isVertexConnected E hs,
    robustConnectivity_iff_isVertexConnected F ht, graph_eq_of_offDiagonal E F hs ht same]

/-- Preserve the original Boolean edge relation and the walks' exact support
lists; this conversion itself is executable when the walks are supplied. -/
def configOfWalks (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) : PathTransmission.Config n f where
  source := s
  destination := d
  edge := E
  paths i := (W i).support

theorem configOfWalks_valid (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hp : ∀ i, (W i).IsPath) :
    PathTransmission.Valid (configOfWalks E hs f s d W) := by
  intro i
  change (W i).support[0]? = some s ∧
    (W i).support[(W i).support.length - 1]? = some d ∧
    (W i).support.Nodup ∧
    ∀ k : Fin (W i).support.length, ∀ q : Fin n,
      (W i).support[k.val + 1]? = some q → E (W i).support[k.val] q = true
  refine ⟨?_, ?_, ((W i).isPath_def).mp (hp i), ?_⟩
  · rw [List.getElem?_eq_getElem (by simp)]
    simp
  · simp only [SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  · intro k q hq
    have hlt := (List.getElem?_eq_some_iff.mp hq).choose
    have hbound : k.val < (W i).length := by
      simp only [SimpleGraph.Walk.length_support] at hlt
      omega
    have hq' : (W i).getVert (k.val + 1) = q :=
      Option.some.inj (((W i).getVert_eq_support_getElem? (by omega)).trans hq)
    rw [SimpleGraph.Walk.support_getElem_eq_getVert, ← hq']
    exact ((W i).adj_getVert_succ hbound).2

theorem configOfWalks_disjoint (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hd : SimpleGraph.InternallyDisjoint W) :
    PathTransmission.InternallyDisjoint (configOfWalks E hs f s d W) := by
  intro i j hij v hi hj
  exact hd hij v hi hj

/-- Empty interiors alone would allow repeated direct paths. Support
injectivity transfers the separate injectivity guarantee from Menger. -/
theorem configOfWalks_injective (E : Adjacency n) (hs : Symmetric E) (f : Nat) (s d : Fin n)
    (W : Fin (2 * f + 1) → (graph E hs).Walk s d) (hi : Function.Injective W) :
    PathTransmission.InjectivePaths (configOfWalks E hs f s d W) := by
  intro i j hij
  exact hi (SimpleGraph.Walk.support_injective hij)

/-- Apply the actual imported finite Menger theorem at 2f+1, starting only
from the book's Boolean-cut robustness assumption. -/
theorem exists_config (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    ∃ c : PathTransmission.Config n f,
      c.source = s ∧ c.destination = d ∧ c.edge = E ∧
      PathTransmission.Valid c ∧ PathTransmission.InternallyDisjoint c ∧
      PathTransmission.InjectivePaths c := by
  have connected := (robustConnectivity_iff_isVertexConnected E hs (2 * f)).mp robust
  obtain ⟨W, hi, hp, hd⟩ :=
    ((Cslib.Algorithms.Lean.MaxFlow.isVertexConnected_iff_forall_exists_injective_internallyDisjoint
      (graph E hs) (2 * f + 1)).mp connected).2 distinct
  exact ⟨configOfWalks E hs f s d W, rfl, rfl, rfl,
    configOfWalks_valid E hs f s d W hp,
    configOfWalks_disjoint E hs f s d W hd,
    configOfWalks_injective E hs f s d W hi⟩

/-- A route certificate is indexed by the original graph and fixed endpoints.
Payloads and faulty environments are absent from its data and construction. -/
structure Certificate (E : Adjacency n) (f : Nat) (s d : Fin n) where
  config : PathTransmission.Config n f
  source_eq : config.source = s
  destination_eq : config.destination = d
  edge_eq : config.edge = E
  valid : PathTransmission.Valid config
  disjoint : PathTransmission.InternallyDisjoint config
  injective : PathTransmission.InjectivePaths config

/-- Noncomputable selection of a finite certificate. This names a witness;
it is not an executable algorithm for finding the routes. -/
noncomputable def certificate (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    Certificate E f s d :=
  let c := (exists_config E hs f robust s d distinct).choose
  let h := (exists_config E hs f robust s d distinct).choose_spec
  ⟨c, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Any such fixed certificate composes with the physical relay theorem,
including absent inputs, all later delivery times, and every cost prefix. -/
theorem Certificate.transmission_guarantees {E : Adjacency n} {s d : Fin n}
    (c : Certificate E f s d) (distinct : s ≠ d)
    {M : Type u} [DecidableEq M] (e : PathTransmission.Environment n M) (input : Option M)
    (hs : e.good s = true) (hd : e.good d = true)
    (budget : ConsistentBroadcast.count (fun v => !e.good v) ≤ f) :
    2 ≤ n ∧
      (∀ t, n - 1 ≤ t → PathTransmission.decode f
        (PathTransmission.run c.config e input t d) = input) ∧
      (∀ t, PathTransmission.messages c.config e input t ≤ (2 * f + 1) * (n - 1)) := by
  have h := PathTransmission.transmission_guarantees c.config e input
    (by simpa only [c.source_eq, c.destination_eq] using distinct) c.valid c.disjoint
    (by simpa only [c.source_eq] using hs) (by simpa only [c.destination_eq] using hd) budget
  simpa only [c.destination_eq] using h

/-- The chosen family depends only on E, symmetry, f, robustness, and distinct
endpoints, before quantifying over payloads, inputs, or faulty traffic.
The cost counts actual honest report copies over every execution prefix. -/
theorem transmission_guarantees (E : Adjacency n) (hs : Symmetric E) (f : Nat)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    let c := certificate E hs f robust s d distinct
    ∀ {M : Type u} [DecidableEq M] (e : PathTransmission.Environment n M) (input : Option M),
      e.good s = true → e.good d = true →
      ConsistentBroadcast.count (fun v => !e.good v) ≤ f →
      2 ≤ n ∧
        (∀ t, n - 1 ≤ t → PathTransmission.decode f
          (PathTransmission.run c.config e input t d) = input) ∧
        (∀ t, PathTransmission.messages c.config e input t ≤ (2 * f + 1) * (n - 1)) := by
  intro c M _ e input hsource hdest budget
  exact c.transmission_guarantees distinct e input hsource hdest budget

end DistributedAlgorithms.VertexConnectivity
