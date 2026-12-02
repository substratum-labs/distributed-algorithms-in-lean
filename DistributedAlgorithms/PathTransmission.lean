import DistributedAlgorithms.ConsistentBroadcast

/-! Certificate-conditioned single-transmission relay (§6.5).
Raw routes and environments remain executable even without certificates. This
module proves neither Menger's theorem nor complete-consensus simulation. -/
namespace DistributedAlgorithms.PathTransmission

open ConsistentBroadcast (count count_mono honest_threshold)

universe u
variable {n f : Nat} {M : Type u}

abbrev Route (f : Nat) := Fin (2 * f + 1)
abbrev State (n f : Nat) (M : Type u) := Fin n → Route f → Option M

structure Config (n f : Nat) where
  source : Fin n
  destination : Fin n
  edge : Fin n → Fin n → Bool
  paths : Route f → List (Fin n)

/-- Specified endpoints, no repeated vertices, and every consecutive edge. -/
def ValidRoute (c : Config n f) (i : Route f) : Prop :=
  (c.paths i)[0]? = some c.source ∧
  (c.paths i)[(c.paths i).length - 1]? = some c.destination ∧
  (c.paths i).Nodup ∧
  ∀ k : Fin (c.paths i).length, ∀ q : Fin n,
    (c.paths i)[k.val + 1]? = some q → c.edge (c.paths i)[k.val] q = true

def Valid (c : Config n f) : Prop := ∀ i, ValidRoute c i

/-- Different indices may share endpoints, including identical direct paths. -/
def InternallyDisjoint (c : Config n f) : Prop :=
  ∀ i j, i ≠ j → ∀ v, v ∈ c.paths i → v ∈ c.paths j →
    v = c.source ∨ v = c.destination

/-- Optional extra condition for a future Menger bridge, unused by relay theorems. -/
def InjectivePaths (c : Config n f) : Prop :=
  ∀ i j, c.paths i = c.paths j → i = j

instance (c : Config n f) (i : Route f) : Decidable (ValidRoute c i) := by
  unfold ValidRoute
  infer_instance

instance (c : Config n f) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

instance (c : Config n f) : Decidable (InternallyDisjoint c) := by
  unfold InternallyDisjoint
  infer_instance

instance (c : Config n f) : Decidable (InjectivePaths c) := by
  unfold InjectivePaths
  infer_instance

structure Packet (M : Type u) where
  tag : Nat
  payload : M
  deriving DecidableEq, Repr

structure Environment (n : Nat) (M : Type u) where
  good : Fin n → Bool
  faulty : Nat → Fin n → Fin n → List (Packet M)

structure Event (n f : Nat) (M : Type u) where
  sender : Fin n
  receiver : Fin n
  route : Route f
  payload : M
  deriving DecidableEq, Repr

def Event.packet (a : Event n f M) : Packet M := ⟨a.route.val, a.payload⟩

/-- First matching numeric tag wins; an empty match is logical absence. -/
def parse (tag : Nat) : List (Packet M) → Option M
  | [] => none
  | a :: rest => if a.tag = tag then some a.payload else parse tag rest

/-- The only use of the source input is initialization. -/
def initial (c : Config n f) (input : Option M) : State n f M :=
  fun v _ => if v = c.source then input else none

/-- Physical round zero is inactive. -/
def hop (c : Config n f) (r : Nat) (i : Route f) : Option (Fin n × Fin n) :=
  match r with
  | 0 => none
  | k + 1 => do
      let p ← (c.paths i)[k]?
      let q ← (c.paths i)[k + 1]?
      pure (p, q)

/-- Self events are filtered even for invalid raw routes. -/
def routeEvent (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) : Option (Event n f M) := do
  match hop c r i with
  | none => none
  | some (p, q) =>
    if p ≠ q ∧ c.edge p q = true ∧ e.good p = true then
      (old p i).map (fun m => ⟨p, q, i, m⟩)
    else none

/-- Ordered actual honest reports, at most one report per route. -/
def events (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : List (Event n f M) :=
  (List.finRange (2 * f + 1)).filterMap (routeEvent c e r old)

/-- Select an event's unique physical port, preserving generated order. -/
def onPort (p q : Fin n) (a : Event n f M) : Option (Packet M) :=
  if a.sender = p ∧ a.receiver = q then some a.packet else none

def honestPort (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) : List (Packet M) :=
  (events c e r old).filterMap (onPort p q)

/-- An honest port is exactly its generated list; a bad port is its full
arbitrary list. Missing nonself edges are masked, and round zero is silent. -/
def port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) : List (Packet M) :=
  if r = 0 then [] else
  if p ≠ q ∧ c.edge p q = true then
    if e.good p then honestPort c e r old p q else e.faulty r p q
  else []

/-- Read only this round's designated predecessor; an empty match overwrites
with none. Unscheduled caches keep the previous round's value. -/
def step (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : State n f M := fun v i =>
  match hop c r i with
  | none => old v i
  | some (p, q) => if q = v then parse i.val (port c e r old p q) else old v i

def run (c : Config n f) (e : Environment n M) (input : Option M) : Nat → State n f M
  | 0 => initial c input
  | t + 1 => step c e (t + 1) (run c e input t)

def pathGood (c : Config n f) (e : Environment n M) (i : Route f) : Bool :=
  (c.paths i).all e.good

def votes [DecidableEq M] (slots : Route f → Option M) (value : Option M) : Nat :=
  count (fun i => decide (slots i = value))

/-- Only f and destination slots enter the decoder, including none as a value. -/
def decode [DecidableEq M] (f : Nat) (slots : Route f → Option M) : Option M :=
  match (List.finRange (2 * f + 1)).find? (fun i => decide (f + 1 ≤ votes slots (slots i))) with
  | none => none
  | some i => slots i

/-- Actual report-copy count over positive physical rounds; no bit-size claim. -/
def messages (c : Config n f) (e : Environment n M) (input : Option M) : Nat → Nat
  | 0 => 0
  | t + 1 => messages c e input t + (events c e (t + 1) (run c e input t)).length

@[simp] theorem hop_zero (c : Config n f) (i : Route f) : hop c 0 i = none := rfl
@[simp] theorem step_zero (c : Config n f) (e : Environment n M) (old : State n f M) :
    step c e 0 old = old := rfl
@[simp] theorem events_zero (c : Config n f) (e : Environment n M) (old : State n f M) :
    events c e 0 old = [] := by simp [events, routeEvent, hop]

/-- Distinct vertices supply the population lower bound, independently of paths. -/
theorem two_le (c : Config n f) (distinct : c.source ≠ c.destination) : 2 ≤ n := by
  have hs := c.source.isLt
  have hd := c.destination.isLt
  have ne : c.source.val ≠ c.destination.val := fun h => distinct (Fin.ext h)
  omega

theorem length_le (c : Config n f) (i : Route f) (valid : ValidRoute c i) :
    (c.paths i).length ≤ n := by
  have h := valid.2.2.1.length_le_of_subset
    (l₂ := List.finRange n) (by intro v _; exact List.mem_finRange v)
  simpa using h

theorem hops_le (c : Config n f) (i : Route f) (valid : ValidRoute c i) :
    (c.paths i).length - 1 ≤ n - 1 := Nat.sub_le_sub_right (length_le c i valid) 1

private theorem position_lt {xs : List α} {k : Nat} {v : α} (h : xs[k]? = some v) :
    k < xs.length := (List.getElem?_eq_some_iff.mp h).choose

private theorem position_mem {xs : List α} {k : Nat} {v : α} (h : xs[k]? = some v) :
    v ∈ xs := List.mem_iff_getElem?.mpr ⟨k, h⟩

private theorem position_unique {xs : List α} (h : xs.Nodup) {j k : Nat} {v : α}
    (hj : xs[j]? = some v) (hk : xs[k]? = some v) : j = k :=
  (h.getElem?_inj (position_lt hj)).mp (hj.trans hk.symm)

private theorem hop_some (c : Config n f) {r : Nat} {i : Route f} {p q : Fin n}
    (h : hop c r i = some (p, q)) :
    0 < r ∧ (c.paths i)[r - 1]? = some p ∧ (c.paths i)[r]? = some q := by
  cases r with
  | zero => simp [hop] at h
  | succ k =>
    simp only [hop] at h
    cases hp : (c.paths i)[k]? <;> cases hq : (c.paths i)[k + 1]? <;>
      simp_all

private theorem hop_at (c : Config n f) {k : Nat} {i : Route f} {p q : Fin n}
    (hp : (c.paths i)[k]? = some p) (hq : (c.paths i)[k + 1]? = some q) :
    hop c (k + 1) i = some (p, q) := by simp [hop, hp, hq]

private theorem valid_hop (c : Config n f) {r : Nat} {i : Route f} {p q : Fin n}
    (valid : ValidRoute c i) (h : hop c r i = some (p, q)) :
    p ≠ q ∧ c.edge p q = true := by
  obtain ⟨hr, hp, hq⟩ := hop_some c h
  constructor
  · intro eq
    subst q
    have := position_unique valid.2.2.1 hp hq
    omega
  · have hk := position_lt hp
    have eq := (List.getElem?_eq_some_iff.mp hp).choose_spec
    have adj := valid.2.2.2 ⟨r - 1, hk⟩ q
    have hq' : (c.paths i)[(r - 1) + 1]? = some q := by
      simpa [Nat.sub_add_cancel hr] using hq
    simpa [eq] using adj hq'

/-- Generated reports expose their exact route, old local cache and real edge. -/
theorem routeEvent_spec (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (a : Event n f M)
    (h : routeEvent c e r old i = some a) :
    a.route = i ∧ hop c r i = some (a.sender, a.receiver) ∧
    a.sender ≠ a.receiver ∧ c.edge a.sender a.receiver = true ∧
    e.good a.sender = true ∧ old a.sender i = some a.payload := by
  unfold routeEvent at h
  cases hh : hop c r i with
  | none => simp [hh] at h
  | some pair =>
    obtain ⟨p, q⟩ := pair
    simp only [hh] at h
    split at h
    next guard =>
      cases hv : old p i with
      | none => simp [hv] at h
      | some m =>
        simp only [hv, Option.map_some, Option.some.injEq] at h
        subst a
        exact ⟨rfl, rfl, guard.1, guard.2.1, guard.2.2, hv⟩
    next => simp at h

theorem event_spec (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (a : Event n f M) (ha : a ∈ events c e r old) :
    hop c r a.route = some (a.sender, a.receiver) ∧
    a.sender ≠ a.receiver ∧ c.edge a.sender a.receiver = true ∧
    e.good a.sender = true ∧ old a.sender a.route = some a.payload := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ha
  obtain ⟨eq, spec⟩ := routeEvent_spec c e r old i a hi
  simpa [eq] using spec

private theorem parse_indexed {k : Nat} (g : Fin k → Option (Packet M))
    (tagged : ∀ j a, g j = some a → a.tag = j.val) (i : Fin k)
    (ids : List (Fin k)) (unique : ids.Nodup) :
    parse i.val (ids.filterMap g) =
      if i ∈ ids then (g i).map Packet.payload else none := by
  induction ids with
  | nil => simp [parse]
  | cons j ids ih =>
    have nd := List.nodup_cons.mp unique
    have ih := ih nd.2
    by_cases eq : i = j
    · subst j
      have ni : i ∉ ids := nd.1
      cases hg : g i with
      | none => simp [hg, ih, ni]
      | some a => simp [hg, parse, tagged i a hg]
    · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h.symm)
      cases hg : g j with
      | none => simpa [hg, eq] using ih
      | some a => simpa [hg, parse, tagged j a hg, ne, eq] using ih

/-- Honest parsing singles out exactly the scheduled route's generated event.
Other route events cannot collide with its tag, even on the same port. -/
theorem parse_honestPort (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (i : Route f) :
    parse i.val (honestPort c e r old p q) =
      ((routeEvent c e r old i).bind (onPort p q)).map Packet.payload := by
  unfold honestPort events
  rw [List.filterMap_filterMap]
  apply (parse_indexed (fun j => (routeEvent c e r old j).bind (onPort p q)) ?_
    i (List.finRange (2 * f + 1)) (List.nodup_finRange _)).trans
  · simp
  · intro j a ha
    cases hh : routeEvent c e r old j with
    | none => simp [hh] at ha
    | some ev =>
      simp only [hh, Option.bind_some, onPort] at ha
      split at ha
      next =>
        cases ha
        exact congrArg Fin.val (routeEvent_spec c e r old j ev hh).1
      next => simp at ha

/-- A real honest scheduled hop copies its own old cache, including none. -/
theorem parse_honest_hop (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (p q : Fin n)
    (hh : hop c r i = some (p, q)) (hne : p ≠ q)
    (edge : c.edge p q = true) (good : e.good p = true) :
    parse i.val (port c e r old p q) = old p i := by
  have hr := (hop_some c hh).1
  have hp : port c e r old p q = honestPort c e r old p q := by
    simp [port, Nat.ne_of_gt hr, hne, edge, good]
  rw [hp, parse_honestPort]
  cases hv : old p i <;> simp [routeEvent, hh, hne, edge, good, hv, onPort, Event.packet]

/-- First-match parsing on an arbitrary bad port has no hidden sanitization. -/
theorem faulty_port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (hr : r ≠ 0) (hne : p ≠ q)
    (edge : c.edge p q = true) (bad : e.good p = false) :
    port c e r old p q = e.faulty r p q := by simp [port, hr, hne, edge, bad]

@[simp] theorem pathGood_iff (c : Config n f) (e : Environment n M) (i : Route f) :
    pathGood c e i = true ↔ ∀ v ∈ c.paths i, e.good v = true := List.all_eq_true

/-- Exact local update on a scheduled honest edge. -/
theorem step_honest_hop (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (p q : Fin n)
    (valid : ValidRoute c i) (hh : hop c r i = some (p, q))
    (good : e.good p = true) : step c e r old q i = old p i := by
  have hg := valid_hop c valid hh
  simpa [step, hh] using parse_honest_hop c e r old i p q hh hg.1 hg.2 good

/-- No other position, round, or predecessor port updates this slot. -/
theorem step_unscheduled (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (v : Fin n)
    (away : (c.paths i)[r]? ≠ some v) : step c e r old v i = old v i := by
  cases hh : hop c r i with
  | none => simp [step, hh]
  | some pair =>
    obtain ⟨p, q⟩ := pair
    have hq := (hop_some c hh).2.2
    have ne : q ≠ v := by intro eq; subst q; exact away hq
    simp [step, hh, ne]

/-- Nodup means a cache is never scheduled again after its own position. -/
theorem slot_persists (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (simple : (c.paths i).Nodup) (k : Nat) (v : Fin n)
    (position : (c.paths i)[k]? = some v) (t : Nat) (later : k ≤ t) :
    run c e input t v i = run c e input k v i := by
  induction t with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ t ih =>
    by_cases eq : k = t + 1
    · rw [eq]
    · have lt : k ≤ t := by omega
      rw [run, step_unscheduled c e (t + 1) _ i v, ih lt]
      intro pos
      have := position_unique simple position pos
      omega

/-- Induction over actual local relay steps, for arbitrary payload or absence. -/
theorem honest_path_position (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (k : Nat) (v : Fin n) (position : (c.paths i)[k]? = some v) :
    run c e input k v i = input := by
  induction k generalizing v with
  | zero =>
    have eq : v = c.source := Option.some.inj (position.symm.trans valid.1)
    simp [run, initial, eq]
  | succ k ih =>
    have bound : k < (c.paths i).length := by have := position_lt position; omega
    let p := (c.paths i)[k]'bound
    have hp : (c.paths i)[k]? = some p := List.getElem?_eq_getElem bound
    have hg : e.good p = true := (pathGood_iff c e i).mp good p (position_mem hp)
    rw [run, step_honest_hop c e (k + 1) _ i p v valid (hop_at c hp position) hg]
    exact ih p hp

theorem honest_path_persistent (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (k : Nat) (v : Fin n) (position : (c.paths i)[k]? = some v)
    (t : Nat) (later : k ≤ t) : run c e input t v i = input := by
  rw [slot_persists c e input i valid.2.2.1 k v position t later]
  exact honest_path_position c e input i valid good k v position

/-- Every honest certified route has arrived by n−1 and stays delivered. -/
theorem honest_path_delivery (c : Config n f) (e : Environment n M) (input : Option M)
    (i : Route f) (valid : ValidRoute c i) (good : pathGood c e i = true)
    (t : Nat) (deadline : n - 1 ≤ t) : run c e input t c.destination i = input :=
  honest_path_persistent c e input i valid good _ c.destination valid.2.1 t
    (Nat.le_trans (hops_le c i valid) deadline)

/-- First faulty vertex, used only in the counting proof. -/
def faultyWitness (c : Config n f) (e : Environment n M) (i : Route f) : Fin n :=
  ((c.paths i).find? (fun v => !e.good v)).getD c.source

private theorem faultyWitness_spec (c : Config n f) (e : Environment n M)
    (i : Route f) (bad : pathGood c e i = false) :
    faultyWitness c e i ∈ c.paths i ∧ e.good (faultyWitness c e i) = false := by
  cases hh : (c.paths i).find? (fun v => !e.good v) with
  | none =>
    have all := List.find?_eq_none.mp hh
    have yes : pathGood c e i = true := by
      rw [pathGood_iff]
      intro v hv
      have := all v hv
      cases h : e.good v <;> simp_all
    simp [bad] at yes
  | some v =>
    have mem := List.mem_of_find?_eq_some hh
    have fault := List.find?_some hh
    simpa [faultyWitness, hh] using And.intro mem fault

/-- Honest endpoints make every chosen faulty witness an internal vertex. -/
theorem faultyWitness_internal (c : Config n f) (e : Environment n M)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (i : Route f) (bad : pathGood c e i = false) :
    faultyWitness c e i ∈ c.paths i ∧ faultyWitness c e i ≠ c.source ∧
      faultyWitness c e i ≠ c.destination := by
  have spec := faultyWitness_spec c e i bad
  refine ⟨spec.1, ?_, ?_⟩ <;> intro eq <;> rw [eq] at spec <;> simp_all

/-- Inject the actual bad route indices into the actual faulty vertices.
No received-slot or good-path-count premise is assumed. -/
theorem faulty_paths_le (c : Config n f) (e : Environment n M)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f) :
    count (fun i => !pathGood c e i) ≤ f := by
  let badRoutes := (List.finRange (2 * f + 1)).filter (fun i => !pathGood c e i)
  let badVertices := (List.finRange n).filter (fun v => !e.good v)
  have bad_of_mem (i : Route f) (hi : i ∈ badRoutes) : pathGood c e i = false := by
    simpa [badRoutes] using hi
  have unique : badRoutes.Nodup := (List.nodup_finRange _).filter _
  have mapped : (badRoutes.map (faultyWitness c e)).Nodup := by
    apply List.pairwise_map.mpr
    apply unique.imp_of_mem
    intro i j hi hj ne eq
    have wi := faultyWitness_internal c e hs hd i (bad_of_mem i hi)
    have wj := faultyWitness_internal c e hs hd j (bad_of_mem j hj)
    have shared := disjoint i j ne (faultyWitness c e i) wi.1 (eq ▸ wj.1)
    exact shared.elim wi.2.1 wi.2.2
  have subset : badRoutes.map (faultyWitness c e) ⊆ badVertices := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have spec := faultyWitness_spec c e i (bad_of_mem i hi)
    simp [badVertices, spec.2]
  have bound := mapped.length_le_of_subset subset
  have cap : badRoutes.length ≤ badVertices.length := by simpa using bound
  have cap' : count (fun i => !pathGood c e i) ≤ count (fun v => !e.good v) := by
    simpa [count, badRoutes, badVertices, List.countP_eq_length_filter] using cap
  exact Nat.le_trans cap' budget

section Decoding
variable [DecidableEq M]

/-- Two different Option values cannot both have a strict majority. -/
theorem threshold_unique (slots : Route f → Option M) (a b : Option M)
    (ha : f + 1 ≤ votes slots a) (hb : f + 1 ≤ votes slots b) : a = b := by
  by_cases eq : a = b
  · exact eq
  · have bound (ids : List (Route f)) :
        ids.countP (fun i => decide (slots i = a)) +
        ids.countP (fun i => decide (slots i = b)) ≤ ids.length := by
      induction ids with
      | nil => simp
      | cons i ids ih =>
        by_cases hia : slots i = a <;> by_cases hib : slots i = b <;>
          simp_all <;> omega
    have total := bound (List.finRange (2 * f + 1))
    simp only [List.length_finRange] at total
    change votes slots a + votes slots b ≤ 2 * f + 1 at total
    omega

/-- Any threshold value is returned, including a threshold of absent values. -/
theorem decode_of_threshold (slots : Route f → Option M) (value : Option M)
    (threshold : f + 1 ≤ votes slots value) : decode f slots = value := by
  unfold decode
  cases found : (List.finRange (2 * f + 1)).find?
      (fun i => decide (f + 1 ≤ votes slots (slots i))) with
  | none =>
    have no := List.find?_eq_none.mp found
    have pos : 0 < (List.finRange (2 * f + 1)).countP
        (fun i => decide (slots i = value)) := by
      change 0 < votes slots value
      omega
    obtain ⟨i, hi, hit⟩ := List.countP_pos_iff.mp pos
    have eq : slots i = value := by simpa using hit
    have := no i hi
    simp [eq, threshold] at this
  | some i =>
    have yes : f + 1 ≤ votes slots (slots i) := by
      simpa using List.find?_some found
    exact threshold_unique slots (slots i) value yes threshold

/-- The node budget supplies f+1 delivered witnesses, rather than assuming them. -/
theorem delivery_threshold (c : Config n f) (e : Environment n M) (input : Option M)
    (valid : Valid c) (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f)
    (t : Nat) (deadline : n - 1 ≤ t) :
    f + 1 ≤ votes (run c e input t c.destination) input := by
  have bad := faulty_paths_le c e disjoint hs hd budget
  have majority := honest_threshold (pathGood c e)
    (fun i => decide (run c e input t c.destination i = input)) bad
    (by intro i hi; simpa using honest_path_delivery c e input i (valid i) hi t deadline)
  have size : 2 * f + 1 - f = f + 1 := by omega
  simpa [size, votes] using majority

/-- The certified relay theorem for arbitrary n, f, M, input and faulty lists.
Path-list injectivity is deliberately absent. No graph existence or consensus
simulation theorem is asserted here. -/
theorem reliable_transmission (c : Config n f) (e : Environment n M) (input : Option M)
    (_distinct : c.source ≠ c.destination) (valid : Valid c)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f)
    (t : Nat) (deadline : n - 1 ≤ t) :
    decode f (run c e input t c.destination) = input :=
  decode_of_threshold _ input (delivery_threshold c e input valid disjoint hs hd budget t deadline)

end Decoding

/-- Every event identifies exactly its actual physical port. -/
theorem onPort_iff (a : Event n f M) (p q : Fin n) (packet : Packet M) :
    onPort p q a = some packet ↔ a.sender = p ∧ a.receiver = q ∧ packet = a.packet := by
  simp only [onPort]
  split <;> simp_all [eq_comm]

/-- Generated tags have no repeated occurrences in the actual ordered list. -/
theorem events_unique_tags (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) :
    (events c e r old).Pairwise (fun a b => a.route ≠ b.route) := by
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_finRange (2 * f + 1)).imp
  intro i j ne a ha b hb same
  have ai := (routeEvent_spec c e r old i a ha).1
  have bj := (routeEvent_spec c e r old j b hb).1
  exact ne (ai.symm.trans (same.trans bj))

/-- Route tags identify generated events uniquely, not merely their payloads. -/
theorem event_route_unique (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (a b : Event n f M)
    (ha : a ∈ events c e r old) (hb : b ∈ events c e r old)
    (same : a.route = b.route) : a = b := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ha
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hb
  have ai := (routeEvent_spec c e r old i a hi).1
  have bj := (routeEvent_spec c e r old j b hj).1
  have ij : i = j := ai.symm.trans (same.trans bj)
  rw [← ij] at hj
  exact Option.some.inj (hi.symm.trans hj)

/-- A generated packet occurs on an honest port iff it is the packet of an
actual event assigned to that sender and receiver. Order is defined by filterMap. -/
theorem honestPort_mem (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (packet : Packet M) :
    packet ∈ honestPort c e r old p q ↔
      ∃ a ∈ events c e r old, a.sender = p ∧ a.receiver = q ∧ packet = a.packet := by
  simp only [honestPort, List.mem_filterMap, onPort_iff]

/-- An actual event's packet is present on precisely its own honest physical
port; no generated copy is silently counted on an unrelated port. -/
theorem event_physical_port (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (a : Event n f M) (ha : a ∈ events c e r old)
    (p q : Fin n) (good : e.good p = true) :
    a.packet ∈ port c e r old p q ↔ a.sender = p ∧ a.receiver = q := by
  have spec := event_spec c e r old a ha
  have hr := (hop_some c spec.1).1
  by_cases edge : p ≠ q ∧ c.edge p q = true
  · have hp : port c e r old p q = honestPort c e r old p q := by
      simp [port, Nat.ne_of_gt hr, edge, good]
    rw [hp, honestPort_mem]
    constructor
    · rintro ⟨b, hb, bp, bq, same⟩
      have tags : a.route = b.route := Fin.ext (congrArg Packet.tag same)
      have eq := event_route_unique c e r old a b ha hb tags
      simpa [eq] using And.intro bp bq
    · rintro ⟨ap, aq⟩
      exact ⟨a, ha, ap, aq, rfl⟩
  · have hp : port c e r old p q = [] := by simp [port, Nat.ne_of_gt hr, edge]
    rw [hp]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨ap, aq⟩
    exact edge (by simpa [← ap, ← aq] using And.intro spec.2.1 spec.2.2.1)

/-- At most one actual report per route in any round, even on raw routes. -/
theorem events_per_round (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) : (events c e r old).length ≤ 2 * f + 1 := by
  simpa [events] using List.length_filterMap_le (routeEvent c e r old)
    (List.finRange (2 * f + 1))

/-- The schedule, not a delivery oracle, excludes all events after n−1. -/
theorem no_events_after (c : Config n f) (e : Environment n M)
    (valid : Valid c) (r : Nat) (after : n - 1 < r) (old : State n f M) :
    events c e r old = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have spec := event_spec c e r old a ha
  have pos := (hop_some c spec.1).2.2
  have bound := length_le c a.route (valid a.route)
  have lt := position_lt pos
  omega

/-- All prefixes are bounded; injections can generate honest forwards and
those forwards remain inside this actual event count. -/
theorem messages_bound (c : Config n f) (e : Environment n M) (input : Option M)
    (valid : Valid c) (t : Nat) : messages c e input t ≤ (2 * f + 1) * (n - 1) := by
  have sharper : ∀ t, messages c e input t ≤ (2 * f + 1) * min t (n - 1) := by
    intro t
    induction t with
    | zero => simp [messages]
    | succ t ih =>
      rw [messages]
      by_cases before : t + 1 ≤ n - 1
      · rw [Nat.min_eq_left before, Nat.mul_succ]
        have prev : min t (n - 1) = t := Nat.min_eq_left (by omega)
        rw [prev] at ih
        have cap := events_per_round c e (t + 1) (run c e input t)
        omega
      · rw [no_events_after c e valid (t + 1) (by omega), List.length_nil, Nat.add_zero,
          Nat.min_eq_right (by omega)]
        have prev : min t (n - 1) = n - 1 := Nat.min_eq_right (by omega)
        simpa [prev] using ih
  exact Nat.le_trans (sharper t) (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))

/-- Empty local caches cannot emit any honest report. -/
theorem events_of_empty (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (empty : ∀ v i, old v i = none) : events c e r old = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have spec := event_spec c e r old a ha
  have value := spec.2.2.2.2
  rw [empty] at value
  cases value

/-- With no source value and silent bad ports, the total cache vector stays empty.
This needs no certificate: it is a property of the actual transition function. -/
theorem silent_run (c : Config n f) (e : Environment n M)
    (silent : ∀ r p q, e.good p = false → e.faulty r p q = [])
    (t : Nat) : ∀ v i, run c e none t v i = none := by
  induction t with
  | zero => intro v i; simp [run, initial]
  | succ t ih =>
    have noEvents := events_of_empty c e (t + 1) (run c e none t) ih
    have emptyPort (p q : Fin n) : port c e (t + 1) (run c e none t) p q = [] := by
      cases hg : e.good p <;>
        simp [port, hg, silent (t + 1) p q, honestPort, noEvents]
    intro v i
    rw [run]
    cases hh : hop c (t + 1) i with
    | none => simp [step, hh, ih]
    | some pair =>
      obtain ⟨p, q⟩ := pair
      simp [step, hh, emptyPort, parse, ih]

/-- An entirely silent execution really costs zero, rather than a fixed budget. -/
theorem silent_messages (c : Config n f) (e : Environment n M)
    (silent : ∀ r p q, e.good p = false → e.faulty r p q = [])
    (t : Nat) : messages c e none t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [messages, ih, events_of_empty c e (t + 1) _ (silent_run c e silent t)]
    rfl

@[simp] theorem port_zero (c : Config n f) (e : Environment n M)
    (old : State n f M) (p q : Fin n) : port c e 0 old p q = [] := by simp [port]

theorem port_missing (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (missing : c.edge p q = false) :
    port c e r old p q = [] := by simp [port, missing]

theorem port_honest (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (p q : Fin n) (positive : r ≠ 0)
    (nonself : p ≠ q) (edge : c.edge p q = true) (good : e.good p = true) :
    port c e r old p q = honestPort c e r old p q := by
  simp [port, positive, nonself, edge, good]

/-- Once a route's positions end, all its caches are immune to later traffic,
without imposing restrictions on arbitrary bad ports. -/
theorem step_finished (c : Config n f) (e : Environment n M) (r : Nat)
    (old : State n f M) (i : Route f) (finished : (c.paths i).length ≤ r)
    (v : Fin n) : step c e r old v i = old v i := by
  apply step_unscheduled
  intro pos
  have := position_lt pos
  omega

/-- Population, delivery and actual report-copy bounds in one certificate API.
Menger and complete-protocol transport simulation remain separate obligations. -/
theorem transmission_guarantees [DecidableEq M]
    (c : Config n f) (e : Environment n M) (input : Option M)
    (distinct : c.source ≠ c.destination) (valid : Valid c)
    (disjoint : InternallyDisjoint c)
    (hs : e.good c.source = true) (hd : e.good c.destination = true)
    (budget : count (fun v => !e.good v) ≤ f) :
    2 ≤ n ∧ (∀ t, n - 1 ≤ t → decode f (run c e input t c.destination) = input) ∧
      (∀ t, messages c e input t ≤ (2 * f + 1) * (n - 1)) :=
  ⟨two_le c distinct,
    fun t ht => reliable_transmission c e input distinct valid disjoint hs hd budget t ht,
    messages_bound c e input valid⟩

end DistributedAlgorithms.PathTransmission
