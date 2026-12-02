import DistributedAlgorithms.SetAgreementRounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Decision obstruction on a carried family of crash executions

Lynch, *Distributed Algorithms*, §7.1.3. The decision argument following the
geometric construction in Herlihy, Rajsbaum and Tuttle, §§2, 5–6, uses only
local replay, face incidence and the safety properties of the protocol.
-/
namespace DistributedAlgorithms.SetAgreementDecisions

open GraphStopping (Execution Protocol stoppingState stoppingInbox event seen extend)
open SetAgreementRounds (Simplex step received completeNetwork SetAgreementSafety)
open StoppingConsensus (live emitted)
open StoppingRounds (stopped)

universe w
variable {n k f : Nat} {V : Type w} {X M : Type*}

/-- An old local history and the sender-indexed histories visible at the next step. -/
def History (n : Nat) (V : Type w) : Nat → Type w
  | 0 => V
  | t+1 => History n V t × Simplex n (History n V t)

/-- All rows use the same inputs, schedule and directed crash fragments. -/
def histories (e : Execution n V) : (t : Nat) → Simplex n (History n V t)
  | 0 => fun q => some (e.input q)
  | t+1 => step (histories e t) e.stop e.fragment t

private theorem live_previous (e : Execution n V) {t q} (h : live e.stop (t+1) q = true) :
    live e.stop t q = true := by
  cases hs : e.stop q <;> simp_all [live]
  omega

theorem histories_domain (e : Execution n V) (t : Nat) (q : Fin n) :
    (histories e t q).isSome = live e.stop t q := by
  induction t with
  | zero =>
    rw [StoppingRounds.live_zero]
    rfl
  | succ t ih =>
    cases alive : live e.stop (t+1) q with
    | false =>
      simp [histories, step, alive]
      rfl
    | true =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (ih.trans (live_previous e alive))
      simp [histories, step, alive, ha]
      rfl

/-- Each visible history is decoded at its sender, then sent to this receiver.
The diagonal is the local send port. A visible sender may intentionally send nothing. -/
def decodeState (P : Protocol n V X M) : (t : Nat) → Fin n → History n V t → X
  | 0, q, a => P.init q a
  | t+1, q, (own, inbox) => P.next q t (decodeState P t q own) fun u =>
      (inbox u).bind fun h => P.send u q t (decodeState P t u h)

/-- Decision output at this boundary, evaluated on the decoded state. -/
def decodeEvent (P : Protocol n V X M) (t : Nat) (q : Fin n) (h : History n V t) :=
  P.decide q t (decodeState P t q h)

/-- Search the observer's own history in increasing boundary order. -/
def decodeSeen (P : Protocol n V X M) : (t : Nat) → Fin n → History n V t → Option V
  | 0, q, h => decodeEvent P 0 q h
  | t+1, q, h => (decodeSeen P t q h.1).or (decodeEvent P (t+1) q h)

private theorem emitted_live (e : Execution n V) {t u q} (h : emitted e.stop e.fragment t u q = true) :
    live e.stop t u = true := by
  cases hs : e.stop u with
  | none => simp [live, hs]
  | some d =>
    by_contra! late
    simp [live, hs] at late
    simp [emitted, hs, Nat.not_lt.mpr late.le, Nat.ne_of_gt late] at h

/-- Replay the real local update on every survivor, including the final sends
of processes which disappear at the new boundary. -/
theorem decode_state_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeState P t q h = stoppingState completeNetwork P e t q := by
  induction t generalizing q with
  | zero =>
    change some (e.input q) = some h at row
    cases row
    rfl
  | succ t ih =>
    unfold histories step at row
    split at row
    · rename_i alive
      obtain ⟨old, oldRow, rfl⟩ := Option.map_eq_some_iff.mp row
      rw [GraphStopping.stoppingState_succ, ite_eq_left alive]
      simp only [decodeState, ih q old oldRow]
      congr 1
      funext u
      rw [GraphStopping.stoppingInbox_eq]
      by_cases self : u = q
      · subst u
        simp [received, oldRow, ih q old oldRow]
      · rw [ite_eq_right self, GraphStopping.arrival_eq]
        cases wire : emitted e.stop e.fragment t u q with
        | false => simp [received, completeNetwork, self, wire]
        | true =>
          have present := (histories_domain e t u).trans (emitted_live e wire)
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp present
          simp [received, completeNetwork, self, wire, hs, ih u s hs]
    · contradiction

theorem decode_event_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeEvent P t q h = event completeNetwork P e t q := by
  have alive := (histories_domain e t q).symm.trans (Option.isSome_iff_exists.mpr ⟨h, row⟩)
  simp [decodeEvent, GraphStopping.event, alive, decode_state_eq P e t q h row]

theorem decode_seen_eq (P : Protocol n V X M) (e : Execution n V) (t : Nat) (q : Fin n)
    (h : History n V t) (row : histories e t q = some h) :
    decodeSeen P t q h = seen completeNetwork P e t q := by
  induction t with
  | zero => simpa [decodeSeen, GraphStopping.seen] using decode_event_eq P e 0 q h row
  | succ t ih =>
    have current := decode_event_eq P e (t+1) q h row
    unfold histories step at row
    split at row
    · obtain ⟨old, oldRow, rfl⟩ := Option.map_eq_some_iff.mp row
      change (decodeSeen P t q old).or _ = _
      rw [current, ih old oldRow]
      simp only [GraphStopping.seen, List.range_succ (n := t+1), List.findSome?_append,
        List.findSome?_cons, List.findSome?_nil]
      cases event completeNetwork P e (t+1) q <;> rfl
    · contradiction

/-- One cutoff freezes the entire prefix. All its live observers become
permanent together, preserving all inputs and each earliest event through r. -/
theorem cutoff_prefix (P : Protocol n V X M) (e : Execution n V) (r : Nat) :
    (extend e r).input = e.input ∧ (stopped (extend e r).stop).length ≤ (stopped e.stop).length ∧
    (∀ p, (extend e r).stop p = none ↔ live e.stop r p = true) ∧
    ∀ p, seen completeNetwork P (extend e r) r p = seen completeNetwork P e r p := by
  let rounds : StoppingRounds.Execution n := ⟨fun _ => false, e.stop, e.fragment⟩
  exact ⟨rfl, StoppingPrefix.extend_fault_count_le rounds r, StoppingPrefix.extend_survivor_iff rounds r,
    GraphStopping.seen_extend completeNetwork P e r r le_rfl⟩

section Parity

variable {U I : Type*} [DecidableEq U] [DecidableEq I]

/-- The boundary before reduction modulo two. A face appears once for
each incident cell and choice of its erased vertex. -/
def boundary (K : Finset (Finset U)) : Multiset (Finset U) :=
  ∑ C ∈ K, C.val.map C.erase

/-- Finite chains on the nonempty palette faces. The two extra multisets
record pairs canceled on either side of a boundary equation over F₂. -/
structure FaceChains (I U : Type*) [DecidableEq I] [DecidableEq U] where
  cells : Finset I → Finset (Finset U)
  dimension : ∀ A, A.Nonempty → ∀ C ∈ cells A, C.card = A.card
  augmentation : ∀ a, (cells {a}).card % 2 = 1
  incidence : ∀ A, 1 < A.card → ∃ L R : Multiset (Finset U),
    boundary (cells A) + (L + L) = (∑ a ∈ A, (cells (A.erase a)).val) + (R + R)

/-- Applying a color map to an injectively labeled cell commutes with deletion. -/
private theorem image_erase_injOn (c : U → I) (C : Finset U) (v : U)
    (hv : v ∈ C) (inj : Set.InjOn c C) :
    (C.erase v).image c = (C.image c).erase (c v) := by
  refine Finset.Subset.antisymm ?_ (Finset.erase_image_subset_image_erase ..)
  intro i hi
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hu
  exact Finset.mem_erase.mpr ⟨fun eq => ne (inj mem hv eq), Finset.mem_image_of_mem c mem⟩

/-- Count the facets missing just the distinguished color. A full cell
contributes one. In a nonfull cell any successful deletion exposes an
injectively colored facet. The other copy of the deleted color gives the
only other successful deletion. -/
theorem facet_parity (c : U → I) (C : Finset U) (A : Finset I) (a : I) (ha : a ∈ A)
    (size : C.card = A.card) (carried : C.image c ⊆ A) :
    (C.filter (fun v => (C.erase v).image c = A.erase a)).card % 2 =
      if C.image c = A then 1 else 0 := by
  let good := fun v => (C.erase v).image c = A.erase a
  change (C.filter good).card % 2 = _
  by_cases full : C.image c = A
  · have inj : Set.InjOn c C := Finset.card_image_iff.mp (full ▸ size.symm)
    obtain ⟨v, hv, cv⟩ := Finset.mem_image.mp (full ▸ ha : a ∈ C.image c)
    have only : C.filter good = {v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hit⟩
        change (C.erase u).image c = A.erase a at hit
        rw [image_erase_injOn c C u hu inj, full] at hit
        have cu : c u ∈ A := carried (Finset.mem_image_of_mem c hu)
        exact inj hu hv (((A.erase_inj cu).mp hit).trans cv.symm)
      · rintro rfl
        exact ⟨hv, by simp [good, image_erase_injOn c C u hv inj, full, cv]⟩
    simp [full, only]
  · rw [ite_eq_right full]
    by_cases empty : C.filter good = ∅
    · simp [empty]
    obtain ⟨v, hv'⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hv, hit⟩ := Finset.mem_filter.mp hv'
    let D := C.erase v
    have imageD : D.image c = A.erase a := hit
    have inj : Set.InjOn c D := Finset.card_image_iff.mp (by
      rw [imageD, Finset.card_erase_of_mem ha]
      simp [D, Finset.card_erase_of_mem hv, size])
    have restore : insert v D = C := Finset.insert_erase hv
    have imageC : C.image c = insert (c v) (A.erase a) := by
      conv_lhs => rw [← restore, Finset.image_insert, imageD]
    have neq : c v ≠ a := fun eq => full (by rw [imageC, eq, Finset.insert_erase ha])
    have mem : c v ∈ D.image c := imageD ▸ Finset.mem_erase.mpr
      ⟨neq, carried (Finset.mem_image_of_mem c hv)⟩
    obtain ⟨w, hw, same⟩ := Finset.mem_image.mp mem
    have wv : w ≠ v := (Finset.mem_erase.mp hw).1
    have criterion (u : U) (hu : u ∈ D) : good u ↔ u = w := by
      have uv := (Finset.mem_erase.mp hu).1
      change (C.erase u).image c = A.erase a ↔ _
      rw [← imageD, ← restore, Finset.erase_insert_of_ne uv.symm, Finset.image_insert,
        image_erase_injOn c D u hu inj]
      have cu := Finset.mem_image_of_mem c hu
      constructor
      · intro eq
        have hmem := eq.symm ▸ cu
        have eqc : c u = c v := by simpa using hmem
        exact inj hu hw (eqc.trans same.symm)
      · rintro rfl
        rw [← same, Finset.insert_erase cu]
    have two : C.filter good = {v, w} := by
      ext u
      by_cases eq : u = v
      · subst u
        simp [hv, hit]
      · have hu : u ∈ C ↔ u ∈ D := by simp [D, eq]
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, eq, false_or, hu]
        exact ⟨fun ⟨mem, h⟩ => (criterion u mem).mp h, fun h => h ▸ ⟨hw, (criterion w hw).mpr rfl⟩⟩
    simp [two, Ne.symm wv]

/-- Test an incidence equation against any collection of codimension-one faces. -/
theorem boundary_count (K : FaceChains I U) (A : Finset I) (many : 1 < A.card)
    (F : Finset U → Prop) [DecidablePred F] :
    (∑ C ∈ K.cells A, (C.filter (fun v => F (C.erase v))).card) % 2 =
    (∑ a ∈ A, ((K.cells (A.erase a)).filter F).card) % 2 := by
  let count : Multiset (Finset U) →+ Nat :=
    ⟨⟨Multiset.countP F, Multiset.countP_zero _⟩, Multiset.countP_add F⟩
  obtain ⟨L, R, incidence⟩ := K.incidence A many
  have balance := congrArg count incidence
  simp only [boundary, map_add, map_sum] at balance
  have left (C : Finset U) : count (C.val.map C.erase) = (C.filter (fun v => F (C.erase v))).card :=
    Multiset.countP_map ..
  have right (S : Finset (Finset U)) : count S.val = (S.filter F).card :=
    Multiset.countP_eq_card_filter ..
  simp only [left, right] at balance
  omega

/-- A carried coloring has odd full-image count on every nonempty palette face. -/
theorem sperner_parity (K : FaceChains I U) (c : U → I)
    (carried : ∀ A, A.Nonempty → ∀ C ∈ K.cells A, C.image c ⊆ A)
    (A : Finset I) (hne : A.Nonempty) :
    ((K.cells A).filter (fun C => C.image c = A)).card % 2 = 1 := by
  induction A using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    by_cases hs : S.Nonempty
    · let A := insert a S
      have haA : a ∈ A := Finset.mem_insert_self ..
      have erase : A.erase a = S := Finset.erase_insert ha
      have many : 1 < A.card := by simpa [A, Finset.card_insert_of_notMem ha] using hs.card_pos
      let F := fun D : Finset U => D.image c = S
      have left : (∑ C ∈ K.cells A, (C.filter (fun v => F (C.erase v))).card) % 2 =
          ((K.cells A).filter (fun C => C.image c = A)).card % 2 := by
        rw [Finset.sum_nat_mod]
        have localCount (C) (hC : C ∈ K.cells A) :=
          facet_parity c C A a haA (K.dimension A hne C hC) (carried A hne C hC)
        simp only [erase] at localCount
        rw [Finset.sum_congr rfl localCount, Finset.sum_boole]
        rfl
      have right : (∑ b ∈ A, ((K.cells (A.erase b)).filter F).card) =
          ((K.cells S).filter F).card := by
        rw [Finset.sum_eq_single a, erase]
        · intro b hb ne
          have bS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left ne
          apply Finset.card_eq_zero.mpr
          apply Finset.filter_eq_empty_iff.mpr
          intro D hD hit
          have sub := carried (A.erase b) ⟨a, Finset.mem_erase.mpr ⟨ne.symm, haA⟩⟩ D hD
          exact (Finset.notMem_erase b A) (sub (hit.symm ▸ bS))
        · exact fun absent => (absent haA).elim
      rw [← left, boundary_count K A many F, right]
      exact ih hs
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      change ((K.cells {a}).filter (fun C => C.image c = {a})).card % 2 = 1
      have single : ({a} : Finset I).Nonempty := Finset.singleton_nonempty a
      rw [Finset.filter_true_of_mem]
      · exact K.augmentation a
      · intro C hC
        have ⟨u, hu⟩ : C.Nonempty := Finset.card_pos.mp (by rw [K.dimension _ single C hC]; simp)
        have sub := carried _ single C hC
        have mem := Finset.mem_image_of_mem c hu
        have eq := Finset.mem_singleton.mp (sub mem)
        exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (eq ▸ mem))

/-- In particular an actual member of the top chain uses every palette index. -/
theorem sperner_cell [Fintype I] [Nonempty I] (K : FaceChains I U) (c : U → I)
    (carried : ∀ A, A.Nonempty → ∀ C ∈ K.cells A, C.image c ⊆ A) :
    ∃ C ∈ K.cells Finset.univ, C.image c = Finset.univ := by
  have odd := sperner_parity K c carried Finset.univ Finset.univ_nonempty
  have pos : 0 < ((K.cells Finset.univ).filter (fun C => C.image c = Finset.univ)).card := by omega
  obtain ⟨C, hC⟩ := Finset.card_pos.mp pos
  exact ⟨C, Finset.mem_filter.mp hC⟩

end Parity

/-- Abstract finite cells with actual named histories at depth r. Each cell
has distinct identities and a single admissible execution witnessing both
its rows and the face restriction on *every* input, including unheard inputs. -/
structure CarrierChains (U : Type*) [DecidableEq U] (n f k r : Nat) {V : Type w}
    (labels : Fin (k+1) ↪ V) extends FaceChains (Fin (k+1)) U where
  vertex : U → Fin n × History n V r
  distinct : ∀ A, A.Nonempty → ∀ C ∈ cells A, Set.InjOn (fun v => (vertex v).1) C
  realize : ∀ A, A.Nonempty → ∀ C ∈ cells A, ∃ e : Execution n V,
    (stopped e.stop).length ≤ f ∧ (∀ q, ∃ i ∈ A, e.input q = labels i) ∧
    ∀ v ∈ C, histories e r (vertex v).1 = some (vertex v).2

/-- A carried family at any boundary forces an admissible execution with a
permanent survivor still undecided through that boundary. The family and its
palette are fixed before testing the protocol. -/
theorem decision_obstruction {U : Type*} [DecidableEq U] {r : Nat} (labels : Fin (k+1) ↪ V)
    (K : CarrierChains U n f k r labels) (P : Protocol n V X M) (safe : SetAgreementSafety P f k) :
    ∃ (e : Execution n V) (p : Fin n), (stopped e.stop).length ≤ f ∧ e.stop p = none ∧
      ∀ t ≤ r, event completeNetwork P e t p = none := by
  classical
  by_contra noWitness
  have decided (e : Execution n V) (budget : (stopped e.stop).length ≤ f) (p) (perm : e.stop p = none) :
      ∃ b, seen completeNetwork P e r p = some b := by
    cases h : seen completeNetwork P e r p with
    | some b => exact ⟨b, rfl⟩
    | none =>
      apply False.elim (noWitness ⟨e, p, budget, perm, ?_⟩)
      exact fun t ht => List.findSome?_eq_none_iff.mp h t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
  let output (v : U) := decodeSeen P r (K.vertex v).1 (K.vertex v).2
  let color (v : U) : Fin (k+1) :=
    if h : ∃ i, output v = some (labels i) then h.choose else 0
  have index (v : U) (i) (hi : output v = some (labels i)) : color v = i := by
    have ex : ∃ j, output v = some (labels j) := ⟨i, hi⟩
    exact labels.injective (Option.some.inj (by simpa [color, ex] using ex.choose_spec.symm.trans hi))
  have joint (A) (hne : A.Nonempty) (C) (hC : C ∈ K.cells A) : ∃ e : Execution n V,
      (stopped e.stop).length ≤ f ∧ ∀ v ∈ C, color v ∈ A ∧
        ∃ t ≤ r, event completeNetwork P e t (K.vertex v).1 = some (labels (color v)) := by
    obtain ⟨e, budget, inputs, rows⟩ := K.realize A hne C hC
    obtain ⟨_, fewer, permanent, preserved⟩ := cutoff_prefix P e r
    refine ⟨e, budget, ?_⟩
    intro v hv
    let p := (K.vertex v).1
    have row := rows v hv
    have alive := (histories_domain e r p).symm.trans (Option.isSome_iff_exists.mpr ⟨_, row⟩)
    obtain ⟨b, first⟩ := decided (extend e r) (fewer.trans budget) p ((permanent p).mpr alive)
    have original := (preserved p).symm.trans first
    obtain ⟨t, ht, obs⟩ := GraphStopping.seen_witness completeNetwork P e r p original
    obtain ⟨q, origin⟩ := safe.validity e budget t p b obs
    obtain ⟨i, hi, input⟩ := inputs q
    have bi := origin.symm.trans input
    have value := (decode_seen_eq P e r p _ row).trans original
    rw [index v i (value.trans (congrArg some bi))]
    exact ⟨hi, t, ht, obs.trans (congrArg some bi)⟩
  obtain ⟨C, hC, full⟩ := sperner_cell K.toFaceChains color fun A hne C hC => by
    obtain ⟨_, _, witness⟩ := joint A hne C hC
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact (witness v hv).1
  obtain ⟨e, budget, witness⟩ := joint Finset.univ Finset.univ_nonempty C hC
  have bound := safe.agreement e budget (Finset.univ.map labels) fun b hb => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp (full ▸ Finset.mem_univ i : i ∈ C.image color)
    obtain ⟨t, _, obs⟩ := (witness v hv).2
    exact ⟨t, (K.vertex v).1, eq ▸ obs⟩
  simp at bound

end DistributedAlgorithms.SetAgreementDecisions
