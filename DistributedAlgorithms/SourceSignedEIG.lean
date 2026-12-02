import DistributedAlgorithms.SourceSignedEIGDelivery
import DistributedAlgorithms.StoppingAgreement

/-!
# Agreement for ordinary and optimized source-signed EIG

Nancy A. Lynch, *Distributed Algorithms* (Morgan Kaufmann, 1996), §§6.2.3–4,
printed pp. 115–116, correctness claim assigned to Exercise 6.16.
Chapter 6 · [English](../docs/chapter-06.en.md#section-6-5).

Two differing honest inputs reach everyone in round one. For a common honest
input, consider the first layer in which an observer sees a different value.
Either an honest signer already broadcast that value, or the selected path
consists entirely of faulty signers. Its length then leaves time for the
observer's next broadcast. The argument allows different observers to retain
different additional values in the optimized algorithm.




-/

namespace DistributedAlgorithms.SourceSignedEIG

variable {n : Nat} {V : Type} [DecidableEq V] (m : Mode) (e : Execution n V)

/-- Non-null slots persist across all later boundaries. -/
theorem slot_retained {i j : Nat} (q : Fin n) {c : Report n V} (le : i ≤ j)
    (mem : c ∈ (localState m e i q).slots) : c ∈ (localState m e j q).slots := by
  induction le with
  | refl => exact mem
  | step _ ih =>
    apply List.mem_append_left
    rwa [older_succ]

private theorem broadcast_retained {t : Nat} {p : Fin n} {c : Report n V}
    (issued : c ∈ sent m e t p) (due : t ≤ e.f+1) (r : Fin n) :
    c ∈ (localState m e (e.f+1) r).slots := by
  cases t with
  | zero => contradiction
  | succ k =>
    exact slot_retained m e r due (List.mem_append_right _ (broadcast_received m e k p r issued))

/-- The signed child of every honest root is in every round-one layer. -/
theorem honest_root_received (p q : Fin n) (hp : e.good p = true) :
    (root e p).sign p ∈ (localState m e 1 q).layer := by
  apply broadcast_received m e 0 p q
  exact (sent_iff m e 0 p _).mpr ⟨hp, Nat.zero_le _, by simp [localOut, root]⟩

private theorem root_at_deadline (p q : Fin n) (hp : e.good p = true) :
    (root e p).sign p ∈ (localState m e (e.f+1) q).slots :=
  slot_retained m e q (by omega : 1 ≤ e.f+1)
    (List.mem_append_right _ (honest_root_received m e p q hp))

/-- A retained non-null decoration has a value different from the reference. -/
def Conflict (a : V) (s : Local n V) := ∃ c ∈ s.slots, c.source.value ≠ a

private theorem first_choice (s : Local n V) (a : V)
    (old : ∀ c ∈ s.older, c.source.value = a) (conflict : Conflict a s) :
    ∃ c ∈ s.layer, c.source.value ≠ a ∧ s.layer.find? (different a) = some c := by
  obtain ⟨d, kept, other⟩ := conflict
  have recent : d ∈ s.layer := (List.mem_append.mp kept).resolve_left (fun h => other (old d h))
  cases found : s.layer.find? (different a) with
  | none => exact False.elim ((List.find?_eq_none.mp found d recent) (by simp [different, other]))
  | some c =>
    exact ⟨c, List.mem_of_find?_eq_some found, by simpa [different] using List.find?_some found, rfl⟩

private theorem selected_relay (k : Nat) (q : Fin n) (good : e.good q = true)
    (room : k+1 ≤ e.f) {c : Report n V} (fresh : q ∉ c.outerFirst)
    (old : ∀ b ∈ (localState m e (k+1) q).older, b.source.value = e.input q)
    (found : (localState m e (k+1) q).layer.find? (different (e.input q)) = some c) :
    c.sign q ∈ sent m e (k+2) q := by
  apply (sent_iff m e (k+1) q _).mpr
  refine ⟨good, room, ?_⟩
  simp only [localOut, Nat.succ_ne_zero, ite_false, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨c, ⟨?_, fresh⟩, rfl⟩
  have unspent : ((localState m e (k+1) q).older.any (different (e.input q))) = false := by
    simp only [List.any_eq_false]
    intro b hb
    simp [different, old b hb]
  cases m with
  | ordinary => exact List.mem_of_find?_eq_some found
  | optimized => simp [root, parents, unspent, found]

/-- A post-root optimized send identifies its exact selected child. The last
signer of that child records the port that supplied it. -/
theorem optimized_relay_choice (k : Nat) (p : Fin n) {out : Report n V}
    (issued : out ∈ sent .optimized e (k+2) p) :
    let s := localState .optimized e (k+1) p
    s.older.any (different (e.input p)) = false ∧
    ∃ c, s.layer.find? (different (e.input p)) = some c ∧ p ∉ c.outerFirst ∧ out = c.sign p := by
  have mem := ((sent_iff .optimized e (k+1) p out).mp issued).2.2
  simp only [localOut, Nat.succ_ne_zero, ite_false, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at mem
  obtain ⟨c, ⟨selected, fresh⟩, rfl⟩ := mem
  dsimp only
  cases spent : (localState .optimized e (k+1) p).older.any (different (e.input p)) with
  | true => simp [parents, root, spent] at selected
  | false =>
    exact ⟨rfl, c, by simpa [parents, root, spent] using selected, fresh, rfl⟩

/-- Two optimized sends after the root must be the same record in the same
round. A same-value arrival can never consume the optional send. -/
theorem optimized_relay_once (i j : Nat) (p : Fin n) {c d : Report n V}
    (hc : c ∈ sent .optimized e (i+2) p) (hd : d ∈ sent .optimized e (j+2) p) :
    i = j ∧ c = d := by
  have ordered {u v : Nat} {x y : Report n V} (hx : x ∈ sent .optimized e (u+2) p)
      (hy : y ∈ sent .optimized e (v+2) p) : ¬ u < v := by
    intro lt
    obtain ⟨_, a, found, _, _⟩ := optimized_relay_choice e u p hx
    have kept := slot_retained .optimized e p (by omega : u+1 ≤ v)
      (List.mem_append_right _ (List.mem_of_find?_eq_some found))
    have unspent := (optimized_relay_choice e v p hy).1
    rw [older_succ] at unspent
    exact List.any_eq_false.mp unspent a kept (List.find?_some found)
  have ij := ordered hc hd
  have ji := ordered hd hc
  obtain rfl : i = j := by omega
  obtain ⟨_, a, fa, _, rfl⟩ := optimized_relay_choice e i p hc
  obtain ⟨_, b, fb, _, rfl⟩ := optimized_relay_choice e i p hd
  rw [Option.some.inj (fa.symm.trans fb)]
  exact ⟨rfl, rfl⟩

omit [DecidableEq V] in
private theorem faulty_path_bound (budget : (faulty e).length ≤ e.f) (path : List (Fin n))
    (simple : path.Nodup) (only : ¬ ∃ p ∈ path, e.good p = true) : path.length ≤ e.f := by
  apply Nat.le_trans (simple.length_le_of_subset (l₂ := faulty e) ?_) budget
  intro p mem
  have bad : e.good p = false := Bool.eq_false_iff.mpr (fun good => only ⟨p, mem, good⟩)
  simp [faulty, bad]

/-- Once an honest observer retains a value different from its own input, all
honest observers retain some such value by the deadline. The particular first
conflict forwarded by another observer may differ. -/
theorem conflict_spreads (admitted : Admissible e) (q : Fin n) (good : e.good q = true)
    (k : Nat) (due : k ≤ e.f+1) (seen : Conflict (e.input q) (localState m e k q)) (r : Fin n) :
    Conflict (e.input q) (localState m e (e.f+1) r) := by
  induction k with
  | zero => simp [Conflict, local_zero, Local.slots, root] at seen
  | succ k ih =>
    by_cases earlier : Conflict (e.input q) (localState m e k q)
    · exact ih (by omega) earlier
    have old (b : Report n V) (mem : b ∈ (localState m e (k+1) q).older) :
        b.source.value = e.input q := by
      rw [older_succ] at mem
      exact Classical.byContradiction fun other => earlier ⟨b, mem, other⟩
    obtain ⟨c, recent, other, found⟩ := first_choice _ _ old seen
    by_cases signed : ∃ p ∈ c.outerFirst, e.good p = true
    · obtain ⟨p, hp, honest⟩ := signed
      obtain ⟨outer, inner, path⟩ := List.append_of_mem hp
      obtain ⟨t, le, issued⟩ := exact_prefix_emitted m e k q p recent honest outer inner path
      exact ⟨_, broadcast_retained m e issued (Nat.le_trans le due) r, other⟩
    · obtain ⟨p, verified⟩ := layer_valid m e k q recent
      obtain ⟨_, _, depth, _, simple, _⟩ := (valid_iff e _ _ _ _).mp verified
      have bound := faulty_path_bound e admitted.1 _ simple signed
      have room : k+1 ≤ e.f := depth ▸ bound
      have fresh : q ∉ c.outerFirst := fun mem => signed ⟨q, mem, good⟩
      have issued := selected_relay m e k q good room fresh old found
      exact ⟨_, broadcast_retained m e issued (by omega) r, other⟩

/-- With a common honest root, either every honest slot has that value or
every honest observer has both that root and a different decoration. -/
theorem common_root_cases (admitted : Admissible e) (a : V)
    (common : ∀ p, e.good p = true → e.input p = a) :
    (∀ q, e.good q = true → ∀ c ∈ (localState m e (e.f+1) q).slots, c.source.value = a) ∨
    (∀ q, e.good q = true → a ∈ (localState m e (e.f+1) q).values ∧
      Conflict a (localState m e (e.f+1) q)) := by
  by_cases any : ∃ p, e.good p = true ∧ Conflict a (localState m e (e.f+1) p)
  · obtain ⟨p, hp, seen⟩ := any
    refine .inr fun q hq => ⟨List.mem_map.mpr ⟨_, root_at_deadline m e q q hq, common q hq⟩, ?_⟩
    rw [← common p hp] at seen ⊢
    exact conflict_spreads m e admitted p hp _ (Nat.le_refl _) seen q
  · exact .inl fun q hq c hc => Classical.byContradiction fun other => any ⟨q, hq, c, hc, other⟩

private theorem choose_uniform (d a : V) (s : Local n V) (has : a ∈ s.values)
    (one : ∀ c ∈ s.slots, c.source.value = a) : StoppingConsensus.decideValue d s.values = a := by
  have ext (v : V) : v ∈ s.values ↔ v ∈ [a] := by
    constructor
    · intro mem
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
      exact List.mem_singleton.mpr (one c hc)
    · intro mem
      exact (List.mem_singleton.mp mem) ▸ has
  simpa [StoppingConsensus.decideValue] using StoppingConsensus.decideValue_ext d ext

private theorem choose_conflict (d a : V) (s : Local n V) (has : a ∈ s.values)
    (conflict : Conflict a s) : StoppingConsensus.decideValue d s.values = d := by
  obtain ⟨c, hc, other⟩ := conflict
  have contains : c.source.value ∈ s.values := List.mem_map.mpr ⟨c, hc, rfl⟩
  cases vals : s.values with
  | nil => rfl
  | cons x xs =>
    apply ite_eq_right
    intro all
    have one (v : V) (mem : v ∈ s.values) : v = x := by
      rw [vals] at mem
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq
      · exact beq_iff_eq.mp (List.all_eq_true.mp all v tail)
    exact other ((one _ contains).trans (one _ has).symm)

private theorem value_received (p r : Fin n) (good : e.good p = true) :
    e.input p ∈ (localState m e (e.f+1) r).values :=
  List.mem_map.mpr ⟨_, root_at_deadline m e p r good, rfl⟩

/-- A conflict witnessed by an honest observer by the deadline suffices for
the default decision at every honest receiver. -/
theorem default_of_conflict (admitted : Admissible e) (p : Fin n) (hp : e.good p = true)
    {k : Nat} (due : k ≤ e.f+1) (seen : Conflict (e.input p) (localState m e k p))
    (q : Fin n) : decision m e q = e.default :=
  choose_conflict _ _ _ (value_received m e p q hp) (conflict_spreads m e admitted p hp k due seen q)

/-- Honest agreement at f+1, for either labelled algorithm and every admitted
traffic function. There is no majority hypothesis. -/
theorem agreement (admitted : Admissible e) (q r : Fin n)
    (hq : e.good q = true) (hr : e.good r = true) : decision m e q = decision m e r := by
  by_cases common : ∀ p, e.good p = true → e.input p = e.input q
  · rcases common_root_cases m e admitted _ common with uniform | diverse
    · exact (choose_uniform _ _ _ (value_received m e q q hq) (uniform q hq)).trans
        (choose_uniform _ _ _ (value_received m e q r hq) (uniform r hr)).symm
    · exact (choose_conflict _ _ _ (diverse q hq).1 (diverse q hq).2).trans
        (choose_conflict _ _ _ (diverse r hr).1 (diverse r hr).2).symm
  · obtain ⟨p, hp, other⟩ : ∃ p, e.good p = true ∧ e.input p ≠ e.input q := by
      apply Classical.byContradiction
      intro none
      exact common fun p hp => Classical.byContradiction fun neq => none ⟨p, hp, neq⟩
    have disagree (u : Fin n) : decision m e u = e.default :=
      choose_conflict _ _ _ (value_received m e q u hq) ⟨_, root_at_deadline m e p u hp, other⟩
    exact (disagree q).trans (disagree r).symm

omit [DecidableEq V] in
/-- Every bounded static population admits an execution with the supplied
stocks and traffic, including the everywhere-empty traffic function. The log
implements the verifier for this very execution. -/
theorem admissible_execution (domain f : Nat) (default : V) (good : Fin n → Bool)
    (input : Fin n → V) (faultyStock : Fin n → List V)
    (traffic : Nat → Fin n → Fin n → Bundle n V) (faultyObserve : Nat → Fin n → Option V)
    (budget : ((List.finRange n).filter fun p => !good p).length ≤ f) (size : f < n) :
    Admissible (⟨domain, f, default, good, input, faultyStock, traffic, faultyObserve⟩ : Execution n V) :=
  ⟨budget, size⟩

omit [DecidableEq V] in
/-- Copying a credential from any initial stock is covered by the supply. -/
theorem stock_in_supply (p : Fin n) {v : V} (hv : v ∈ stock e p) : v ∈ supply e :=
  List.mem_flatMap.mpr ⟨p, List.mem_finRange p, hv⟩

/-- Every non-null decoration at an honest node carries a value in the source
supply, including its local unsigned process path at the root. -/
theorem slot_supplied (q : Fin n) (good : e.good q = true) (k : Nat) {c : Report n V}
    (mem : c ∈ (localState m e k q).slots) : c.source.value ∈ supply e := by
  induction k with
  | zero =>
    have eq : c = root e q := by simpa [local_zero, Local.slots] using mem
    exact eq ▸ stock_in_supply e q (by simp [stock, good, root])
  | succ k ih =>
    rcases List.mem_append.mp mem with old | new
    · exact ih ((older_succ m e k q) ▸ old)
    · obtain ⟨p, verified⟩ := layer_valid m e k q new
      exact ((valid_iff e _ _ _ _).mp verified).2.1

/-- If every initial stock is exactly the same singleton by membership, each
honest decision is that value. Repetition of a credential is immaterial. -/
theorem singleton_validity (v : V) (all : ∀ p w, w ∈ stock e p ↔ w = v)
    (q : Fin n) (good : e.good q = true) : decision m e q = v := by
  have own := (all q (e.input q)).mp (by simp [stock, good])
  apply choose_uniform
  · exact own ▸ value_received m e q q good
  · intro c mem
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp (slot_supplied m e q good _ mem)
    exact (all p _).mp hp

theorem observe_before (q : Fin n) (good : e.good q = true) (t : Nat) (early : t < e.f+1) : observe m e q t = none := by
  simp [observe, good, Nat.not_le_of_lt early]

theorem observe_from (q : Fin n) (good : e.good q = true) (t : Nat) (due : e.f+1 ≤ t) :
    observe m e q t = some (decision m e q) := by simp [observe, good, due]

/-- Agreement is observable at any two boundaries on or after the deadline. -/
theorem observations_agree (admitted : Admissible e) (q r : Fin n)
    (hq : e.good q = true) (hr : e.good r = true) {i j : Nat} (hi : e.f+1 ≤ i) (hj : e.f+1 ≤ j) :
    observe m e q i = observe m e r j := by
  rw [observe_from m e q hq i hi, observe_from m e r hr j hj, agreement m e admitted q r hq hr]

end DistributedAlgorithms.SourceSignedEIG
