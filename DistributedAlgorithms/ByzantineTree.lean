import DistributedAlgorithms.StoppingTreeLookup

namespace DistributedAlgorithms.ByzantineTree

/-- A slot is accepted only when exactly one well-formed occurrence was received.
Unexpected labels are ignored by selecting occurrences for the expected label first. -/
def normalizeSlot {V : Type} (occurrences : List (Option V)) : Option V :=
  match occurrences with
  | [some v] => some v
  | _ => none

/-- Enumerate names, not values: equal payloads remain separate votes. -/
def eligible {n : Nat} (path : List (Fin n)) :=
  (List.finRange n).filter fun p => p ∉ path

private theorem partition (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun a => !(p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases hp : p a <;> simp [hp] at * <;> omega

theorem eligible_size {n : Nat} (path : List (Fin n)) (nd : path.Nodup) :
    (eligible path).length + path.length = n := by
  let included := (List.finRange n).filter fun p => p ∈ path
  have sub : path ⊆ included := by intro a m; simp [included,m]
  have back : included ⊆ path := by intro a m; simpa [included] using m
  have unique : included.Nodup := (List.nodup_finRange n).filter _
  have eq : path.length = included.length := Nat.le_antisymm (nd.length_le_of_subset sub)
    (unique.length_le_of_subset back)
  have split := partition (List.finRange n) (fun p => decide (p ∈ path))
  simpa [eligible,included,Nat.add_comm,← eq] using split

theorem eligible_honest_majority {n f : Nat} (path : List (Fin n))
    (good : Fin n → Bool) (nd : path.Nodup) (depth : path.length ≤ f)
    (size : 3*f<n) (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f) :
    (eligible path).length < 2*((eligible path).filter good).length := by
  have le := eligible_size path nd
  have count := partition (eligible path) good
  have sub : ((eligible path).filter fun p => !(good p)) ⊆
      (List.finRange n).filter (fun p => !(good p)) := by
    intro a m
    exact List.mem_filter.mpr ⟨List.mem_finRange a,(List.mem_filter.mp m).2⟩
  have unique : ((eligible path).filter fun p => !(good p)).Nodup := ((List.nodup_finRange n).filter _).filter _
  have bound := unique.length_le_of_subset sub
  omega

/-- Per-round, per-receiver, per-port occurrences at each expected label.
`none` denotes malformed content; the empty list denotes an omitted slot. -/
structure Execution (n : Nat) (V : Type) where
  input : Fin n → V
  good : Fin n → Bool
  fallback : V
  faultyWire : Nat → Fin n → Fin n → List (Fin n) → List (Option V)

/-- Honest bundles are computed from the sender's preceding tree. -/
def honestBundle {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) : List (List (Fin n) × V) :=
  ((DistributedAlgorithms.StoppingTree.paths n h).filter fun l => p ∉ l).map
    fun l => (l, tree l)

/-- Each admissible slot in an honest bundle contains the sender's actual tree value. -/
theorem honestBundle_mem {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) (l : List (Fin n))
    (hl : l ∈ DistributedAlgorithms.StoppingTree.paths n h) (fresh : p ∉ l) :
    (l, tree l) ∈ honestBundle h p tree := by
  exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simpa using fresh⟩, rfl⟩

/-- Bundle labels are unique because the enumerated level is unique. -/
theorem honestBundle_nodup {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) :
    ((honestBundle h p tree).map Prod.fst).Nodup := by
  unfold honestBundle
  rw [List.map_map]
  change ((List.filter (fun l => p ∉ l) (DistributedAlgorithms.StoppingTree.paths n h)).map id).Nodup
  rw [List.map_id]
  exact (DistributedAlgorithms.StoppingTree.level_nodup n h).filter _

private theorem lookup_mapped {K V : Type} [BEq K] [LawfulBEq K]
    (xs : List K) (f : K → V) (k : K) :
    (xs.map fun x => (x, f x)).lookup k =
      if k ∈ xs then some (f k) else none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : k = x
    · subst x; simp
    · have hb : (k == x) = false := by simp [h]
      simp [List.lookup_cons, hb, ih, h]

/-- Lookup is determined by the actual enumeration and the sender's freshness filter. -/
theorem honestBundle_lookup {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) (l : List (Fin n)) :
    (honestBundle h p tree).lookup l =
      if l.length = h ∧ l.Nodup ∧ p ∉ l then some (tree l) else none := by
  rw [honestBundle, lookup_mapped]
  simp [DistributedAlgorithms.StoppingTree.path_mem_iff, and_assoc]

/-- A packet carries its originating port along with the finite bundle. -/
def honestWire {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) : Fin n × List (List (Fin n) × V) :=
  (p, honestBundle h p tree)

/-- Parse just the expected port and label. Honest lookup yields zero or one occurrence. -/
def parseHonest {n : Nat} {V : Type} (p : Fin n) (l : List (Fin n))
    (packet : Fin n × List (List (Fin n) × V)) : List (Option V) :=
  if packet.1 = p then
    match packet.2.lookup l with
    | some v => [some v]
    | none => []
  else []

theorem honestWire_lookup {n : Nat} {V : Type} (h : Nat) (p : Fin n)
    (tree : List (Fin n) → V) (l : List (Fin n)) :
    parseHonest p l (honestWire h p tree) =
      if l.length = h ∧ l.Nodup ∧ p ∉ l then [some (tree l)] else [] := by
  simp only [parseHonest, honestWire, ↓reduceIte, honestBundle_lookup]
  by_cases H : l.length = h ∧ l.Nodup ∧ p ∉ l <;> simp [H]

/-- Histories install only the new level. For a good port (including the local
self-copy), its report is the actual previous tree entry; faulty ports are
normalized independently for every recipient and expected label. -/
def history {n : Nat} {V : Type} (e : Execution n V) :
    Nat → Fin n → List (Fin n) → V
  | 0, q, l => if l = [] then e.input q else e.fallback
  | t+1, q, l =>
    if l.length = t+1 ∧ l.Nodup then
      match l.getLast? with
      | none => e.fallback
      | some p =>
        let stem := l.dropLast
        if e.good p then
          let packet := if p = q then honestWire t q (history e t q)
            else honestWire t p (history e t p)
          (normalizeSlot (parseHonest p stem packet)).getD e.fallback
        else (normalizeSlot (e.faultyWire t q p stem)).getD e.fallback
    else history e t q l

theorem history_persist {n : Nat} {V : Type} (e : Execution n V)
    (t : Nat) (q : Fin n) (l : List (Fin n)) (h : l.length ≠ t+1) :
    history e (t+1) q l = history e t q l := by
  simp [history, h]

/-- An admissible new entry is installed from its identified port. -/
theorem history_fresh {n : Nat} {V : Type} (e : Execution n V)
    (t : Nat) (q p : Fin n) (l : List (Fin n))
    (len : l.length = t) (nd : l.Nodup) (fresh : p ∉ l) :
    history e (t+1) q (l ++ [p]) =
      if e.good p then history e t p l
      else (normalizeSlot (e.faultyWire t q p l)).getD e.fallback := by
  by_cases self : p = q
  · subst q
    simp [history, len, List.nodup_append, nd, honestWire_lookup, fresh, normalizeSlot]
  · simp [history, len, List.nodup_append, nd, self, honestWire_lookup, fresh, normalizeSlot]

/-- A good port gives all receivers the sender's previous value. -/
theorem honest_raw {n : Nat} {V : Type} (e : Execution n V)
    (t : Nat) (q p : Fin n) (l : List (Fin n))
    (len : l.length = t) (nd : l.Nodup) (fresh : p ∉ l)
    (hp : e.good p = true) :
    history e (t+1) q (l ++ [p]) = history e t p l := by
  simp [history_fresh e t q p l len nd fresh, hp]

/-- Strict majority on the list of eligible names, preserving multiplicity. -/
def vote {n : Nat} {V : Type} [DecidableEq V]
    (path : List (Fin n)) (values : Fin n → V) (fallback : V) : V :=
  let voters := eligible path
  let count := fun v => voters.countP (fun p => decide (values p = v))
  match voters.find? (fun p => decide (voters.length < 2 * count (values p))) with
  | some p => values p
  | none => fallback

/-- Resolve bottom up for the given remaining height; zero leaves raw data. -/
def resolve {n : Nat} {V : Type} [DecidableEq V]
    (raw : List (Fin n) → V) (fallback : V) : Nat → List (Fin n) → V
  | 0, path => raw path
  | h+1, path => vote path (fun p => resolve raw fallback h (path ++ [p])) fallback

end DistributedAlgorithms.ByzantineTree
