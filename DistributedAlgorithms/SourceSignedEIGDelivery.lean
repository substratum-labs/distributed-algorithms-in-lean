import DistributedAlgorithms.SourceSignedEIGModel

/-!
# Verified deliveries in source-signed EIG

Lynch, *Distributed Algorithms* (1996), §§6.2.3–4, pp. 115–116, Exercise 6.16.
Chapter 6 · [English](../docs/chapter-06.en.md#section-6-5).

Every honest output survives the same decoder used for Byzantine bundles.
Conversely each honest signature inside a decoration has an exact witness in
the computed send history, even when the observer occurs inside the path.
-/

namespace DistributedAlgorithms.SourceSignedEIG

variable {n : Nat} {V : Type} [DecidableEq V] (m : Mode) (e : Execution n V)

theorem local_zero (q : Fin n) : localState m e 0 q = ⟨[], [root e q]⟩ := by
  simp [localState, run]

theorem older_succ (k : Nat) (q : Fin n) :
    (localState m e (k+1) q).older = (localState m e k q).slots := by
  simp [localState, run, step]

theorem layer_iff (k : Nat) (q : Fin n) (c : Report n V) :
    c ∈ (localState m e (k+1) q).layer ↔ k ≤ e.f ∧ ∃ p,
      c ∈ receivePort e (run m e (k+1)).log (k+1) p (delivery m e (k+1) p q) := by
  by_cases active : k ≤ e.f <;> simp [localState, run, step, incoming, delivery, List.mem_flatMap, active]

theorem sent_iff (k : Nat) (p : Fin n) (c : Report n V) :
    c ∈ sent m e (k+1) p ↔ e.good p = true ∧ k ≤ e.f ∧
      c ∈ localOut m (root e p).source k p (localState m e k p) := by
  by_cases active : e.good p = true ∧ k ≤ e.f
  · simp [sent, boxes, localState, active]
  · simp [sent, boxes, localState, active, ← and_assoc]

theorem valid_iff (log : Log n V) (k : Nat) (p : Fin n) (c : Report n V) :
    valid e log k p c = true ↔ c.source.domain = e.domain ∧ c.source.value ∈ supply e ∧
      c.outerFirst.length = k ∧ c.outerFirst.head? = some p ∧ c.outerFirst.Nodup ∧
      signatures e log c.source c.outerFirst = true := by
  simp [valid]

omit [DecidableEq V] in
private theorem decorated_iff (xs : List (Report n V)) (c : Report n V) :
    c ∈ decorate xs ↔ xs.find? (fun d => d.outerFirst == c.outerFirst) = some c := by
  constructor
  · intro h
    obtain ⟨path, _, found⟩ := List.mem_filterMap.mp h
    have same : c.outerFirst = path := by simpa using List.find?_some found
    simpa only [same] using found
  · intro found
    apply List.mem_filterMap.mpr
    refine ⟨c.outerFirst, List.mem_eraseDups.mpr ?_, found⟩
    exact List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some found, rfl⟩

private theorem parsed (log : Log n V) (k : Nat) (p : Fin n) (b : Bundle n V)
    {c : Report n V} (h : c ∈ receivePort e log k p b) :
    some c ∈ b ∧ valid e log k p c = true := by
  have found := (decorated_iff _ _).mp h
  obtain ⟨raw, ok⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found)
  obtain ⟨a, inWire, eq⟩ := List.mem_filterMap.mp raw
  exact ⟨(show a = some c from eq) ▸ inWire, ok⟩

theorem layer_valid (k : Nat) (q : Fin n) {c : Report n V}
    (h : c ∈ (localState m e (k+1) q).layer) :
    ∃ p, valid e (run m e (k+1)).log (k+1) p c = true := by
  obtain ⟨_, p, port⟩ := (layer_iff m e k q c).mp h
  exact ⟨p, (parsed e _ _ _ _ port).2⟩

private theorem layer_unique (k : Nat) (q : Fin n) {c d : Report n V}
    (hc : c ∈ (localState m e (k+1) q).layer) (hd : d ∈ (localState m e (k+1) q).layer)
    (eq : c.outerFirst = d.outerFirst) : c = d := by
  obtain ⟨_, p, hp⟩ := (layer_iff m e k q c).mp hc
  obtain ⟨_, u, hu⟩ := (layer_iff m e k q d).mp hd
  have lastP := ((valid_iff e _ _ _ _).mp (parsed e _ _ _ _ hp).2).2.2.2.1
  have lastU := ((valid_iff e _ _ _ _).mp (parsed e _ _ _ _ hu).2).2.2.2.1
  rw [eq, lastU] at lastP
  cases Option.some.inj lastP
  have firstC := (decorated_iff _ _).mp hp
  have firstD := (decorated_iff _ _).mp hu
  rw [eq] at firstC
  exact Option.some.inj (firstC.symm.trans firstD)

private theorem layer_depth (k : Nat) (q : Fin n) {c : Report n V}
    (mem : c ∈ (localState m e (k+1) q).layer) : c.outerFirst.length = k+1 := by
  obtain ⟨p, ok⟩ := layer_valid m e k q mem
  exact ((valid_iff e _ _ p c).mp ok).2.2.1

private theorem slot_depth (k : Nat) (q : Fin n) {c : Report n V}
    (mem : c ∈ (localState m e k q).slots) : c.outerFirst.length ≤ k := by
  induction k with
  | zero =>
    have eq : c = root e q := by simpa [local_zero, Local.slots] using mem
    simp [eq, root]
  | succ k ih =>
    rcases List.mem_append.mp mem with old | new
    · exact Nat.le_succ_of_le (ih ((older_succ m e k q) ▸ old))
    · exact Nat.le_of_eq (layer_depth m e k q new)

private theorem slots_unique (k : Nat) (q : Fin n) {c d : Report n V}
    (hc : c ∈ (localState m e k q).slots) (hd : d ∈ (localState m e k q).slots)
    (path : c.outerFirst = d.outerFirst) : c = d := by
  induction k with
  | zero =>
    simp only [local_zero, Local.slots, List.nil_append, List.mem_singleton] at hc hd
    exact hc.trans hd.symm
  | succ k ih =>
    have separate {x y : Report n V} (old : x ∈ (localState m e k q).slots)
        (new : y ∈ (localState m e (k+1) q).layer) : x.outerFirst ≠ y.outerFirst := by
      intro eq
      have bound := slot_depth m e k q old
      rw [eq, layer_depth m e k q new] at bound
      omega
    simp only [Local.slots, List.mem_append] at hc hd
    rw [older_succ] at hc hd
    rcases hc with oldC | newC <;> rcases hd with oldD | newD
    · exact ih oldC oldD
    · exact False.elim (separate oldC newD path)
    · exact False.elim (separate oldD newC path.symm)
    · exact layer_unique m e k q newC newD path

/-- The value of a retained decoration can be read at its exact chronological
label. Per-port duplicate resolution and exact depth make this lookup unambiguous. -/
theorem lookup_retained (k : Nat) (q : Fin n) {c : Report n V}
    (mem : c ∈ (localState m e k q).slots) :
    (localState m e k q).lookup c.label = some c.source.value := by
  simp only [Local.lookup, Report.label, List.reverse_reverse]
  cases found : (localState m e k q).slots.find? (fun d => d.outerFirst == c.outerFirst) with
  | none => exact False.elim (List.find?_eq_none.mp found c mem (by simp))
  | some d =>
    have eq := slots_unique m e k q (List.mem_of_find?_eq_some found) mem
      (by simpa using List.find?_some found)
    simp [eq]

/-- Exactly the non-null label lookups contribute to the decision list. -/
theorem value_iff_lookup (k : Nat) (q : Fin n) (v : V) :
    v ∈ (localState m e k q).values ↔ ∃ label, (localState m e k q).lookup label = some v := by
  constructor
  · intro mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact ⟨c.label, lookup_retained m e k q hc⟩
  · rintro ⟨label, read⟩
    unfold Local.lookup at read
    cases found : (localState m e k q).slots.find? (fun c => c.outerFirst == label.reverse) with
    | none => simp [found] at read
    | some c =>
      exact List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some found, by simpa [found] using read⟩

private theorem parent_mem (own : V) (s : Local n V) {c : Report n V}
    (h : c ∈ parents m own s) : c ∈ s.layer := by
  cases m with
  | ordinary => exact h
  | optimized =>
    by_cases spent : s.older.any (different own) = true
    · simp [parents, spent] at h
    · exact List.mem_of_find?_eq_some (by simpa [parents, spent] using h)

private theorem root_send {p : Fin n} {c : Report n V} (h : c ∈ sent m e 1 p) :
    c = (root e p).sign p := by
  simpa [localOut, root] using ((sent_iff m e 0 p c).mp h).2.2

private theorem relay_parent (k : Nat) {p : Fin n} {c : Report n V}
    (h : c ∈ sent m e (k+2) p) :
    ∃ d ∈ (localState m e (k+1) p).layer, p ∉ d.outerFirst ∧ c = d.sign p := by
  have parent := ((sent_iff m e (k+1) p c).mp h).2.2
  simp only [localOut, Nat.succ_ne_zero, ite_false, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at parent
  obtain ⟨d, ⟨mem, fresh⟩, rfl⟩ := parent
  exact ⟨d, parent_mem m _ _ mem, fresh, rfl⟩

private theorem sent_unique (k : Nat) (p : Fin n) {c d : Report n V}
    (hc : c ∈ sent m e (k+1) p) (hd : d ∈ sent m e (k+1) p)
    (eq : c.outerFirst = d.outerFirst) : c = d := by
  cases k with
  | zero => exact (root_send m e hc).trans (root_send m e hd).symm
  | succ k =>
    obtain ⟨a, ha, _, rfl⟩ := relay_parent m e k hc
    obtain ⟨b, hb, _, rfl⟩ := relay_parent m e k hd
    have same := layer_unique m e k p ha hb (List.cons.inj eq).2
    rw [same]

private theorem log_step (k : Nat) (p : Fin n) :
    (run m e (k+1)).log[p.val] = sent m e (k+1) p ++ (run m e k).log[p.val] := by
  simp [run, step, extend, sent]

theorem logged_iff (k : Nat) (p : Fin n) (c : Report n V) :
    c ∈ (run m e k).log[p.val] ↔ ∃ t ≤ k, c ∈ sent m e t p := by
  induction k with
  | zero => simp [run, sent]
  | succ k ih =>
    rw [log_step, List.mem_append, ih]
    constructor
    · rintro (now | ⟨t, le, old⟩)
      · exact ⟨k+1, Nat.le_refl _, now⟩
      · exact ⟨t, by omega, old⟩
    · rintro ⟨t, ht, mem⟩
      by_cases eq : t = k+1
      · exact .inl (eq ▸ mem)
      · exact .inr ⟨t, by omega, mem⟩

private theorem signatures_grow (k : Nat) (source : Credential V) (path : List (Fin n))
    (ok : signatures e (run m e k).log source path = true) :
    signatures e (run m e (k+1)).log source path = true := by
  induction path with
  | nil => rfl
  | cons p ps ih =>
    simp only [signatures, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at ok ⊢
    exact ⟨ok.1.imp_right (fun h => (log_step m e k p) ▸ List.mem_append_right _ h), ih ok.2⟩

/-- An honest output has a fresh signature in the current send phase and all
its inner signatures still verify in the extended log. -/
theorem sent_valid (k : Nat) (p : Fin n) {c : Report n V} (h : c ∈ sent m e (k+1) p) :
    valid e (run m e (k+1)).log (k+1) p c = true := by
  have logged := (logged_iff m e (k+1) p c).mpr ⟨k+1, Nat.le_refl _, h⟩
  have good := ((sent_iff m e k p c).mp h).1
  apply (valid_iff e _ _ _ _).mpr
  cases k with
  | zero =>
    obtain rfl := root_send m e h
    have supplied : e.input p ∈ supply e := List.mem_flatMap.mpr
      ⟨p, List.mem_finRange p, by simp [stock, good]⟩
    simpa [root, Report.sign, signatures, good, supplied] using logged
  | succ k =>
    obtain ⟨d, mem, fresh, rfl⟩ := relay_parent m e k h
    obtain ⟨u, validD⟩ := layer_valid m e k p mem
    obtain ⟨domain, supplied, depth, _, simple, signed⟩ := (valid_iff e _ _ _ _).mp validD
    refine ⟨domain, supplied, by simp [Report.sign, depth], rfl,
      List.nodup_cons.mpr ⟨fresh, simple⟩, ?_⟩
    have inner := signatures_grow m e (k+1) d.source d.outerFirst signed
    simpa [Report.sign, signatures, good, inner] using logged

/-- Reliable complete-network delivery includes the local self-copy. -/
theorem broadcast_received (k : Nat) (p q : Fin n) {c : Report n V}
    (h : c ∈ sent m e (k+1) p) : c ∈ (localState m e (k+1) q).layer := by
  have good := ((sent_iff m e k p c).mp h).1
  apply (layer_iff m e k q c).mpr
  refine ⟨((sent_iff m e k p c).mp h).2.1, p, (decorated_iff _ _).mpr ?_⟩
  let xs := ((delivery m e (k+1) p q).filterMap id).filter (valid e (run m e (k+1)).log (k+1) p)
  have raw : (delivery m e (k+1) p q).filterMap id = sent m e (k+1) p := by
    simp [delivery, wire, sent, good]
  have mem : c ∈ xs := List.mem_filter.mpr ⟨raw ▸ h, sent_valid m e k p h⟩
  change xs.find? _ = some c
  cases found : xs.find? (fun d => d.outerFirst == c.outerFirst) with
  | none =>
    exact False.elim (((List.find?_eq_none.mp found) c mem) (by simp))
  | some d =>
    have checked : d ∈ xs := List.mem_of_find?_eq_some found
    have issued := raw ▸ (List.mem_filter.mp checked).1
    exact congrArg some (sent_unique m e k p issued h (by simpa using List.find?_some found))

private theorem signature_suffix (log : Log n V) (source : Credential V)
    (outer inner : List (Fin n)) (p : Fin n) (good : e.good p = true)
    (ok : signatures e log source (outer ++ p :: inner) = true) :
    (⟨source, p :: inner⟩ : Report n V) ∈ log[p.val] := by
  induction outer with
  | nil =>
    simp only [List.nil_append, signatures, good, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, List.contains_iff_mem] at ok
    exact ok.1
  | cons u us ih =>
    simp only [List.cons_append, signatures, Bool.and_eq_true] at ok
    exact ih ok.2

/-- Any honest signer inside a received path emitted exactly the indicated
prefix (including the source credential) no later than this reception. -/
theorem exact_prefix_emitted (k : Nat) (q p : Fin n) {c : Report n V}
    (seen : c ∈ (localState m e (k+1) q).layer) (good : e.good p = true)
    (outer inner : List (Fin n)) (path : c.outerFirst = outer ++ p :: inner) :
    ∃ t ≤ k+1, (⟨c.source, p :: inner⟩ : Report n V) ∈ sent m e t p := by
  obtain ⟨u, ok⟩ := layer_valid m e k q seen
  have signed := ((valid_iff e _ _ _ _).mp ok).2.2.2.2.2
  rw [path] at signed
  exact (logged_iff m e _ _ _).mp (signature_suffix e _ _ _ _ _ good signed)

end DistributedAlgorithms.SourceSignedEIG
