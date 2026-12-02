import DistributedAlgorithms.OptFloodSet
import DistributedAlgorithms.StoppingTreeLookup

/-!
# OptEIGStop

Lynch, *Distributed Algorithms* (1996), §6.2.3, printed pp. 114–115.
This is the OptFloodSet simulation for the main text and Exercise 6.15.
Transition `t → t+1` executes round `t+1`. A wire report names the sender's
parent slot. The receiving update appends the sender. Its local copy uses
only its own scheduled report. Null slots take no space in the list.

All processes retain their immutable input. An arrival stamp is the send
index of the first processed peer conflict. The cache keeps the exact child
selected in increasing sender order, including when equal values tie.

Chapter 6 readers · [English](../docs/chapter-06.en.md).
-/

namespace DistributedAlgorithms.OptEIGStop
open StoppingConsensus (Schedule PartialSends live emitted)
open StoppingTree (paths path_extend path_length path_simple)

variable {n : Nat} {V : Type}

structure Report (n : Nat) (V : Type) where
  label : List (Fin n)
  value : V
  deriving Repr, DecidableEq

def Report.child (r : Report n V) (u : Fin n) : Report n V :=
  ⟨r.label ++ [u], r.value⟩

structure State (n : Nat) (V : Type) where
  slots : List (Report n V)
  first : Option (Nat × Report n V)
  deriving Repr, DecidableEq

def lookup (st : State n V) (l : List (Fin n)) : Option V :=
  (st.slots.find? (fun r => r.label == l)).map Report.value

def project (st : State n V) : SparseStopping.State V :=
  ⟨st.first.map (fun w => w.2.value), st.first.map Prod.fst⟩

/-- The locally scheduled payload, before the sender-liveness and port gates. -/
def localPayload (own : V) (f t : Nat) (st : State n V) : Option (Report n V) :=
  if t < f+1 then
    if t = 0 then some ⟨[], own⟩
    else if st.first.map (fun w => w.1 + 1) = some t then st.first.map Prod.snd else none
  else none

/-- Children from physical peer packets in strictly increasing port order. -/
def children (inbox : Fin n → Option (Report n V)) : List (Report n V) :=
  (List.finRange n).filterMap fun u => (inbox u).map (·.child u)

variable [DecidableEq V]

def update (own : V) (v : Fin n) (t : Nat) (st : State n V)
    (self : Option (Report n V)) (inbox : Fin n → Option (Report n V)) : State n V :=
  let peers := children inbox
  let slots := st.slots ++ (self.map (·.child v)).toList ++ peers
  let first := match st.first with
    | some w => some w
    | none => (peers.find? (fun r => r.value != own)).map (t, ·)
  ⟨slots, first⟩

variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

def run : Nat → Fin n → State n V
  | 0, v => ⟨[⟨[], x v⟩], none⟩
  | t+1, v =>
    let old := run t
    let ps := fun u => localPayload (x u) f t (old u)
    if live s (t+1) v then
      update (x v) v t (old v) (ps v) (fun u => SparseStopping.packet s g t ps u v)
    else old v

def payload (t : Nat) (u : Fin n) := localPayload (x u) f t (run x s g f t u)

/-- A live pre-state offers a broadcast even if the crash fragment is empty. -/
def offer (t : Nat) (u : Fin n) :=
  if live s t u then payload x s g f t u else none

/-- A peer packet carries the parent label. This gate also counts sends to frozen peers. -/
def packet (t : Nat) (u v : Fin n) :=
  SparseStopping.packet s g t (payload x s g f t) u v

private abbrev inbox (t : Nat) (v : Fin n) := fun u => packet x s g f t u v

private theorem run_step (t : Nat) (v : Fin n) (h : live s (t+1) v = true) :
    run x s g f (t+1) v = update (x v) v t (run x s g f t v)
      (payload x s g f t v) (inbox x s g f t v) := by
  simp only [run, h, ite_true]
  rfl

theorem frozen (t : Nat) (v : Fin n) (h : live s (t+1) v = false) :
    run x s g f (t+1) v = run x s g f t v := by simp [run, h]

omit [DecidableEq V] in
private theorem payload_map (own : V) (f t : Nat) (st : State n V) :
    (localPayload own f t st).map Report.value =
      SparseStopping.localPayload own (f+1) t (project st) := by
  simp only [localPayload, SparseStopping.localPayload]
  split <;> try rfl
  split <;> try rfl
  simp only [project, Option.map_map, Function.comp_def]
  split <;> simp [Option.map_map, Function.comp_def]

omit [DecidableEq V] in
private theorem children_map (box : Fin n → Option (Report n V)) :
    (children box).map Report.value = (List.finRange n).filterMap
      (fun u => (box u).map Report.value) := by
  simp [children, List.map_filterMap, Option.map_map, Function.comp_def, Report.child]

/-- Erasing the chosen child gives exactly the first different sparse value. -/
theorem first_projects (own : V) (box : Fin n → Option (Report n V)) :
    ((children box).find? (fun r => r.value != own)).map Report.value =
      SparseStopping.firstDifferent own (fun u => (box u).map Report.value) := by
  rw [SparseStopping.firstDifferent, ← children_map, List.find?_map]
  rfl

/-- Projection commutes with processing even for simultaneous competing reports. -/
theorem update_projects (own : V) (v : Fin n) (t : Nat) (st : State n V)
    (self : Option (Report n V)) (box : Fin n → Option (Report n V)) :
    project (update own v t st self box) =
      SparseStopping.install own t (project st) (fun u => (box u).map Report.value) := by
  cases old : st.first with
  | some w => simp [update, project, SparseStopping.install, old]
  | none =>
    simp only [update, project, old, Option.map_none, SparseStopping.install, ← first_projects]
    cases (children box).find? (fun r => r.value != own) <;> rfl

omit [DecidableEq V] in
private theorem map_packet (ps : Fin n → Option (Report n V)) (t : Nat) (u v : Fin n) :
    (SparseStopping.packet s g t ps u v).map Report.value =
      SparseStopping.packet s g t (fun p => (ps p).map Report.value) u v := by
  cases h : emitted s g t u v <;> simp [SparseStopping.packet, h]

/-- Same inputs, crash times, directed fragments, first witness and arrival stamp. -/
theorem run_projects (t : Nat) (v : Fin n) :
    project (run x s g f t v) = SparseStopping.run x s g f t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    cases h : live s (t+1) v with
    | false => rw [frozen x s g f t v h, ih]; simp [SparseStopping.run, h]
    | true =>
      rw [run_step x s g f t v h, update_projects, ih]
      simp only [SparseStopping.run, h, ite_true]
      congr 1
      funext u
      simp only [inbox, packet, map_packet, payload, payload_map, ih]

theorem payload_projects (t : Nat) (u : Fin n) :
    (payload x s g f t u).map Report.value = SparseStopping.payload x s g f t u := by
  simp only [payload, payload_map, run_projects, SparseStopping.payload]

theorem packet_projects (t : Nat) (u v : Fin n) :
    (packet x s g f t u v).map Report.value =
      SparseStopping.packet s g t (SparseStopping.payload x s g f t) u v := by
  simp only [packet, map_packet, payload_projects]

private theorem live_of_emit {t u v} (h : emitted s g t u v = true) : live s t u = true := by
  cases k : s u with
  | none => simp [live, k]
  | some d =>
    by_cases late : d < t
    · rw [StoppingConsensus.silent_after_crash s g u v d t k late] at h
      contradiction
    · simp [live, k, Nat.le_of_not_gt late]

theorem packet_eq_offer (t : Nat) (u v : Fin n) :
    packet x s g f t u v = if emitted s g t u v then offer x s g f t u else none := by
  cases h : emitted s g t u v with
  | false => simp [packet, SparseStopping.packet, h]
  | true => simp [packet, SparseStopping.packet, h, offer, live_of_emit s g h]

/-- Changes to the cache can only select an actual child from this round's peer inbox. -/
theorem first_conflict (t : Nat) (v : Fin n) (alive : live s (t+1) v = true)
    (old : (run x s g f t v).first = none) :
    (run x s g f (t+1) v).first =
      ((children (fun u => packet x s g f t u v)).find? (fun r => r.value != x v)).map (t, ·) := by
  rw [run_step x s g f t v alive]
  simp [update, old]

private theorem cache_cases {t v k r}
    (h : (run x s g f (t+1) v).first = some (k, r)) :
    (run x s g f t v).first = some (k, r) ∨
    (run x s g f t v).first = none ∧ live s (t+1) v = true ∧ k = t ∧
      (children (inbox x s g f t v)).find? (fun e => e.value != x v) = some r := by
  cases hl : live s (t+1) v with
  | false => exact .inl (by rwa [frozen x s g f t v hl] at h)
  | true =>
    cases old : (run x s g f t v).first with
    | some w =>
      left
      rw [run_step x s g f t v hl] at h
      simpa [update, old] using h
    | none =>
      rw [first_conflict x s g f t v hl old] at h
      obtain ⟨e, chosen, eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨rfl, rfl, rfl, chosen⟩

omit [DecidableEq V] in
private theorem mem_children {box : Fin n → Option (Report n V)} {e : Report n V} :
    e ∈ children box ↔ ∃ u r, box u = some r ∧ r.child u = e := by
  simp [children, List.mem_filterMap, Option.map_eq_some_iff]

private theorem mem_step (t : Nat) (v : Fin n) (e : Report n V) :
    e ∈ (run x s g f (t+1) v).slots ↔ e ∈ (run x s g f t v).slots ∨
    live s (t+1) v = true ∧ ((∃ r, payload x s g f t v = some r ∧ r.child v = e) ∨
      e ∈ children (inbox x s g f t v)) := by
  cases h : live s (t+1) v with
  | false => simp [frozen x s g f t v h]
  | true =>
    rw [run_step x s g f t v h]
    simp [update, List.mem_append, Option.map_eq_some_iff]

private theorem root_mem (t : Nat) (v : Fin n) :
    ⟨[], x v⟩ ∈ (run x s g f t v).slots := by
  induction t with
  | zero => simp [run]
  | succ t ih => exact (mem_step ..).mpr (.inl ih)

private theorem cached_mem {t v k r} (h : (run x s g f t v).first = some (k, r)) :
    r ∈ (run x s g f t v).slots := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    apply (mem_step ..).mpr
    rcases cache_cases x s g f h with old | ⟨_, hl, _, chosen⟩
    · exact .inl (ih old)
    · exact .inr ⟨hl, .inr (List.mem_of_find?_eq_some chosen)⟩

private theorem payload_cases {t u r} (h : payload x s g f t u = some r) :
    t ≤ f ∧ ((t = 0 ∧ r = ⟨[], x u⟩) ∨
      ∃ k, (run x s g f t u).first = some (k, r) ∧ k+1 = t) := by
  unfold payload localPayload at h
  split at h
  next time =>
    refine ⟨Nat.le_of_lt_succ time, ?_⟩
    split at h
    next hz => exact .inl ⟨hz, (Option.some.inj h).symm⟩
    next =>
      split at h
      next due =>
        obtain ⟨⟨k, e⟩, stored, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .inr ⟨k, stored, by simpa [stored] using due⟩
      next => contradiction
  next => contradiction

private theorem payload_mem {t u r} (h : payload x s g f t u = some r) :
    r ∈ (run x s g f t u).slots := by
  rcases (payload_cases x s g f h).2 with ⟨_, rfl⟩ | ⟨_, hw, _⟩
  · exact root_mem x s g f t u
  · exact cached_mem x s g f hw

/-- Read all actual decorations, including the root and unselected conflicts. -/
def values (st : State n V) := st.slots.map Report.value

/-- Erasing the whole tree by value membership gives the semantic OW, even
after the first witness and at a process that has frozen. -/
theorem values_match_learned (t : Nat) (v : Fin n) (a : V) :
    a ∈ values (run x s g f t v) ↔ a ∈ OptFloodSet.learned x s g f t v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hl : live s (t+1) v with
    | false => simpa only [frozen x s g f t v hl, OptFloodSet.learned, hl, Bool.false_eq_true,
        ite_false] using ih
    | true =>
      rw [run_step x s g f t v hl]
      simp only [values, update, List.map_append, List.mem_append, children_map, inbox,
        packet_projects, OptFloodSet.learned, hl, ite_true]
      change (_ ∨ _) ∨ _ ↔ _ ∨ _
      constructor
      · rintro ((old | self) | peer)
        · exact .inl (ih.mp old)
        · obtain ⟨e, mem, rfl⟩ := List.mem_map.mp self
          obtain ⟨r, ps, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
          exact .inl (ih.mp (List.mem_map.mpr ⟨r, payload_mem x s g f ps, rfl⟩))
        · exact .inr peer
      · rintro (old | peer)
        · exact .inl (.inl (ih.mpr old))
        · exact .inr peer

private theorem own_value (t : Nat) (v : Fin n) : x v ∈ values (run x s g f t v) :=
  List.mem_map.mpr ⟨_, root_mem x s g f t v, rfl⟩

private theorem value_retained {t v a} (seen : a ∈ values (run x s g f t v)) :
    a ∈ values (run x s g f (t+1) v) := by
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp seen
  exact List.mem_map.mpr ⟨r, (mem_step ..).mpr (.inl mem), rfl⟩

/-- Absence of a first witness characterizes a tree containing only its input. -/
theorem quiet_iff (t : Nat) (v : Fin n) :
    (run x s g f t v).first = none ↔ ∀ a ∈ values (run x s g f t v), a = x v := by
  have witness := OptFloodSet.diverse_iff_witness x s g f t v
  rw [← run_projects x s g f t v] at witness
  constructor
  · intro quiet a seen
    by_cases eq : a = x v
    · exact eq
    · have div := witness.mp ⟨a, (values_match_learned ..).mp seen, x v,
            (values_match_learned ..).mp (own_value ..), eq⟩
      simp [project, quiet] at div
  · intro only
    cases h : (run x s g f t v).first with
    | none => rfl
    | some w =>
      obtain ⟨a, ha, b, hb, ne⟩ := witness.mpr (by simp [project, h])
      exact False.elim (ne ((only a ((values_match_learned ..).mpr ha)).trans
        (only b ((values_match_learned ..).mpr hb)).symm))

private theorem payload_of_packet {t u v r} (got : packet x s g f t u v = some r) :
    payload x s g f t u = some r := by
  unfold packet SparseStopping.packet at got
  split at got
  · exact got
  · contradiction

/- At every name already on the path the value was known before the next
receipt. In particular a returning packet can only notify a process about
a value it already has. We carry this fact forward when the cache freezes. -/
private structure History (t depth : Nat) (v : Fin n) (r : Report n V) : Prop where
  level : r.label ∈ paths n depth
  fresh : v ∉ r.label
  origin : r.value = x (r.label.head?.getD v)
  known : ∀ j ∈ r.label, r.value ∈ values (run x s g f t j)

private theorem history_of_payload {t}
    (cache : ∀ {u k r}, (run x s g f t u).first = some (k, r) → History x s g f t (k+1) u r)
    {u r} (due : payload x s g f t u = some r) : History x s g f t t u r := by
  rcases (payload_cases x s g f due).2 with ⟨rfl, rfl⟩ | ⟨k, stored, stamp⟩
  · exact ⟨by simp [paths], by simp, rfl, by simp⟩
  · exact stamp ▸ cache stored

omit [DecidableEq V] in
private theorem child_origin {r : Report n V} {u} (v : Fin n)
    (origin : r.value = x (r.label.head?.getD u)) :
    (r.child u).value = x ((r.child u).label.head?.getD v) := by
  cases h : r.label <;> simpa [Report.child, h] using origin

private theorem child_known {t u r} (due : payload x s g f t u = some r)
    (parent : History x s g f t t u r) (j : Fin n) (mem : j ∈ (r.child u).label) :
    r.value ∈ values (run x s g f t j) := by
  rcases List.mem_append.mp mem with earlier | last
  · exact parent.known j earlier
  · obtain rfl := List.mem_singleton.mp last
    exact List.mem_map.mpr ⟨_, payload_mem x s g f due, rfl⟩

private theorem cache_history {t v k r} (stored : (run x s g f t v).first = some (k, r)) :
    History x s g f t (k+1) v r := by
  induction t generalizing v k r with
  | zero => contradiction
  | succ t ih =>
    rcases cache_cases x s g f stored with old | ⟨quiet, _, rfl, chosen⟩
    · have prev := ih old
      exact ⟨prev.level, prev.fresh, prev.origin,
        fun j mem => value_retained x s g f (prev.known j mem)⟩
    · obtain ⟨u, p, got, rfl⟩ := mem_children.mp (List.mem_of_find?_eq_some chosen)
      have due := payload_of_packet x s g f got
      have parent := history_of_payload x s g f (fun h => ih h) due
      have known := child_known x s g f due parent
      have diff : p.value ≠ x v := by simpa [Report.child] using List.find?_some chosen
      exact ⟨path_extend parent.level parent.fresh,
        fun mem => diff ((quiet_iff x s g f _ v).mp quiet _ (known v mem)),
        child_origin x v parent.origin, fun j mem => value_retained x s g f (known j mem)⟩

private theorem payload_history {t u r} (due : payload x s g f t u = some r) :
    History x s g f t t u r :=
  history_of_payload x s g f (fun h => cache_history x s g f h) due

/-- Every populated slot has a simple label of depth at most the number of
completed rounds. Its first name determines its value, with the owner at the root. -/
theorem slot_history {t v r} (mem : r ∈ (run x s g f t v).slots) :
    r.label.length ≤ t ∧ r.label ∈ paths n r.label.length ∧
    r.value = x (r.label.head?.getD v) := by
  induction t with
  | zero =>
    obtain rfl : r = ⟨[], x v⟩ := List.mem_singleton.mp mem
    exact ⟨Nat.le_refl _, by simp [paths], rfl⟩
  | succ t ih =>
    have child {p u} (due : payload x s g f t u = some p) :
        (p.child u).label.length ≤ t+1 ∧ (p.child u).label ∈ paths n (p.child u).label.length ∧
        (p.child u).value = x ((p.child u).label.head?.getD v) := by
      have parent := payload_history x s g f due
      have level := path_extend parent.level parent.fresh
      have len := path_length level
      exact ⟨Nat.le_of_eq len, len.symm ▸ level, child_origin x v parent.origin⟩
    rcases (mem_step ..).mp mem with old | ⟨_, self | peers⟩
    · obtain ⟨bound, shape⟩ := ih old
      exact ⟨Nat.le_succ_of_le bound, shape⟩
    · obtain ⟨p, due, rfl⟩ := self
      exact child due
    · obtain ⟨u, p, got, rfl⟩ := mem_children.mp peers
      exact child (payload_of_packet x s g f got)

/-- The populated list represents a partial tree. A label reads a value exactly
when that decorated slot occurs in the list. The origin law makes lookup functional. -/
theorem lookup_iff (t : Nat) (v : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f t v) l = some a ↔ ⟨l, a⟩ ∈ (run x s g f t v).slots := by
  let slots := (run x s g f t v).slots
  let hit := fun e : Report n V => e.label == l
  change (slots.find? hit).map Report.value = some a ↔ _
  constructor
  · intro h
    obtain ⟨⟨key, val⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : key = l := by simpa [hit] using List.find?_some found
    exact List.mem_of_find?_eq_some found
  · intro mem
    have existsHit : (slots.find? hit).isSome = true :=
      List.find?_isSome.mpr ⟨⟨l, a⟩, mem, by simp [hit]⟩
    obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp existsHit
    have key : b.label = l := by simpa [hit] using List.find?_some found
    have hb := (slot_history x s g f (List.mem_of_find?_eq_some found)).2.2
    have ha := (slot_history x s g f mem).2.2
    rw [found]
    exact congrArg some ((hb.trans (by rw [key])).trans ha.symm)

/-- Every populated slot survives later updates and stops at the same owner. -/
theorem lookup_retained {t T v l a} (later : t ≤ T)
    (read : lookup (run x s g f t v) l = some a) : lookup (run x s g f T v) l = some a := by
  induction later with
  | refl => exact read
  | step _ ih => exact (lookup_iff ..).mpr ((mem_step ..).mpr (.inl ((lookup_iff ..).mp ih)))

theorem lookup_root (t : Nat) (v : Fin n) : lookup (run x s g f t v) [] = some (x v) :=
  (lookup_iff ..).mpr (root_mem ..)

/-- The selected report really is stored under its precise incoming label.
The recording transition determines its depth even after later updates or a crash. -/
theorem cached_parent {t v k r} (stored : (run x s g f t v).first = some (k, r)) :
    lookup (run x s g f t v) r.label = some r.value ∧
      r.label ∈ paths n (k+1) ∧ v ∉ r.label := by
  have hist := cache_history x s g f stored
  exact ⟨(lookup_iff ..).mpr (cached_mem x s g f stored), hist.level, hist.fresh⟩

/-- A broadcast at a live pre-state reads the claimed parent at level t.
The appended sender is admissible. The transmitted parent has at most f names. -/
theorem offered_parent {t u r} (sent : offer x s g f t u = some r) :
    lookup (run x s g f t u) r.label = some r.value ∧
    r.label ∈ paths n t ∧ u ∉ r.label ∧ r.label.length = t ∧ t ≤ f := by
  unfold offer at sent
  split at sent
  · have hist := payload_history x s g f sent
    exact ⟨(lookup_iff ..).mpr (payload_mem x s g f sent), hist.level, hist.fresh,
      path_length hist.level, (payload_cases x s g f sent).1⟩
  · contradiction

/-- A peer destination may already occur in the incoming path. Every name on
that path already knew the value at the send boundary, including the last sender. -/
theorem packet_path {t u v r} (got : packet x s g f t u v = some r) :
    r.label.length = t ∧ t ≤ f ∧ (r.child u).label ∈ paths n (t+1) ∧
    (∀ j ∈ (r.child u).label, r.value ∈ values (run x s g f t j)) := by
  have due := payload_of_packet x s g f got
  have parent := payload_history x s g f due
  exact ⟨path_length parent.level, (payload_cases x s g f due).1,
    path_extend parent.level parent.fresh, child_known x s g f due parent⟩

/-- The single source for decorating child `l ++ [u]` at receiver `v`.
A local offer can be copied only when the receiver executes its update. -/
def decorationSource (t : Nat) (u v : Fin n) :=
  if u = v then offer x s g f t u else packet x s g f t u v

private theorem live_before {t v} (alive : live s (t+1) v = true) : live s t v = true := by
  cases h : s v <;> simp_all [live] <;> omega

omit [DecidableEq V] in
private theorem child_eq {r : Report n V} {u j : Fin n} {l : List (Fin n)} {a : V} :
    r.child u = ⟨l ++ [j], a⟩ ↔ u = j ∧ r = ⟨l, a⟩ := by
  cases r
  simp [Report.child, List.append_singleton_inj, and_left_comm, and_assoc]

private theorem source_depth {t u v l a}
    (h : decorationSource x s g f t u v = some ⟨l, a⟩) : l.length = t := by
  unfold decorationSource at h
  split at h
  · exact (offered_parent x s g f h).2.2.2.1
  · exact path_length (payload_history x s g f (payload_of_packet x s g f h)).level

private theorem child_step (t : Nat) (v u : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f (t+1) v) (l ++ [u]) = some a ↔
    lookup (run x s g f t v) (l ++ [u]) = some a ∨
      live s (t+1) v = true ∧ decorationSource x s g f t u v = some ⟨l, a⟩ := by
  rw [lookup_iff, lookup_iff, mem_step, mem_children]
  apply or_congr_right
  apply and_congr_right
  intro alive
  simp only [child_eq]
  by_cases self : u = v
  · subst u
    simp [decorationSource, offer, live_before s alive, inbox, packet, SparseStopping.packet,
      StoppingConsensus.no_self_send]
  · simp [decorationSource, self, Ne.symm self, inbox]

/-- Exact lookup for every nonroot slot, also after freezing. A missing or
unscheduled source leaves it null. The local source uses only the scheduled
offer. A delivered peer packet affects the slot only if the receiver updates. -/
theorem lookup_child_iff (T : Nat) (v u : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f T v) (l ++ [u]) = some a ↔
    l.length < T ∧ live s (l.length+1) v = true ∧
      decorationSource x s g f l.length u v = some ⟨l, a⟩ := by
  induction T with
  | zero => simp [lookup, run]
  | succ t ih =>
    rw [child_step, ih]
    constructor
    · rintro (⟨lt, got⟩ | ⟨hl, src⟩)
      · exact ⟨Nat.lt_succ_of_lt lt, got⟩
      · have eq := source_depth x s g f src
        rw [eq]
        exact ⟨Nat.lt_succ_self _, hl, src⟩
    · rintro ⟨lt, got⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | now
      · exact .inl ⟨earlier, got⟩
      · exact .inr (now ▸ got)

/-- After the last update all senders are silent and the whole tree and cache persist. -/
theorem after_deadline (t : Nat) (v : Fin n) (past : f+1 ≤ t) :
    payload x s g f t v = none ∧ run x s g f (t+1) v = run x s g f t v := by
  have silent (u : Fin n) : payload x s g f t u = none := by
    simp [payload, localPayload, Nat.not_lt_of_ge past]
  refine ⟨silent v, ?_⟩
  cases hl : live s (t+1) v with
  | false => exact frozen x s g f t v hl
  | true =>
    rw [run_step x s g f t v hl]
    have empty (u : Fin n) : inbox x s g f t v u = none := by
      simp [inbox, packet, SparseStopping.packet, silent]
    have noChildren : children (inbox x s g f t v) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro u _
      simp [empty]
    rw [silent]
    cases run x s g f t v with
    | mk slots first => cases first <;> simp [update, noChildren]

/-- The first round offers the root, even at a process crashing on transition zero. -/
theorem offer_initial (u : Fin n) : offer x s g f 0 u = some ⟨[], x u⟩ := by
  cases h : s u <;> simp [offer, live, h, payload, localPayload]

/-- A later broadcast is due exactly one transition after installation of its
precise child and only through the deadline at a live sender. -/
theorem offer_relay_iff (t : Nat) (u : Fin n) (r : Report n V) :
    offer x s g f (t+1) u = some r ↔ live s (t+1) u = true ∧ t+1 ≤ f ∧
      (run x s g f (t+1) u).first = some (t, r) := by
  constructor
  · intro sent
    unfold offer at sent
    split at sent
    next active =>
      obtain ⟨le, initial | ⟨k, stored, stamp⟩⟩ := payload_cases x s g f sent
      · exact False.elim (Nat.succ_ne_zero _ initial.1)
      · exact ⟨active, le, Nat.succ.inj stamp ▸ stored⟩
    next => contradiction
  · rintro ⟨active, time, stored⟩
    simp [offer, active, payload, localPayload, Nat.lt_succ_of_le time, stored]

/-- Through the send horizon, a process makes its one later offer exactly
when this update first changed the value set from singleton to diverse. -/
theorem offer_on_first_conflict (t : Nat) (u : Fin n) :
    (offer x s g f (t+1) u).isSome = true ↔ live s (t+1) u = true ∧ t+1 ≤ f ∧
      (∀ a ∈ values (run x s g f t u), a = x u) ∧
      (∃ a ∈ values (run x s g f (t+1) u), a ≠ x u) := by
  rw [← quiet_iff]
  have conflict : (∃ a ∈ values (run x s g f (t+1) u), a ≠ x u) ↔
      (run x s g f (t+1) u).first ≠ none := by
    change _ ↔ ¬ (run x s g f (t+1) u).first = none
    rw [quiet_iff]
    simp
  rw [conflict, Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, sent⟩
    obtain ⟨alive, time, stored⟩ := (offer_relay_iff ..).mp sent
    refine ⟨alive, time, ?_, by simp [stored]⟩
    rcases cache_cases x s g f stored with old | ⟨quiet, _⟩
    · have impossible := (cache_history x s g f old).level
      have len := path_length impossible
      have bound := (slot_history x s g f (cached_mem x s g f old)).1
      omega
    · exact quiet
  · rintro ⟨alive, time, quiet, installed⟩
    obtain ⟨⟨k, r⟩, stored⟩ := Option.ne_none_iff_exists'.mp installed
    rcases cache_cases x s g f stored with old | ⟨_, _, eq, _⟩
    · rw [quiet] at old; contradiction
    · exact ⟨r, (offer_relay_iff ..).mpr ⟨alive, time, eq ▸ stored⟩⟩

theorem unique_rebroadcast {t h u p q} (pt : 0 < t) (ph : 0 < h)
    (ht : offer x s g f t u = some p) (hh : offer x s g f h u = some q) : t = h := by
  have erase {k r} (due : offer x s g f k u = some r) :
      SparseStopping.payload x s g f k u = some r.value := by
    unfold offer at due
    split at due
    · rw [← payload_projects, due]; rfl
    · contradiction
  exact SparseStopping.unique_rebroadcast x s g f t h u p.value q.value
    (Nat.ne_of_gt pt) (Nat.ne_of_gt ph) (erase ht) (erase hh)

/-- Decide by the actual decorated values. Repeated decorations of a single
value decide that value. Any two distinct decorations give the common default. -/
def decision (d : V) (v : Fin n) : Option V :=
  if live s (f+1) v then some (StoppingConsensus.decideValue d (values (run x s g f (f+1) v)))
  else none

theorem choice_projects (d : V) (t : Nat) (v : Fin n) :
    StoppingConsensus.decideValue d (values (run x s g f t v)) =
      if (SparseStopping.run x s g f t v).witness.isSome then d else x v := by
  let vs := values (run x s g f t v)
  have same (a : V) : a ∈ vs ↔ a ∈ x v :: vs := by
    simp only [List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ own_value x s g f t v) id⟩
  rw [StoppingConsensus.decideValue_ext d same, ← run_projects]
  have all : vs.all (· == x v) = true ↔ (run x s g f t v).first = none := by
    rw [quiet_iff, List.all_eq_true]
    simp [vs]
  cases old : (run x s g f t v).first with
  | none => simp [StoppingConsensus.decideValue, all.mpr old, project, old]
  | some w =>
    have diff : ¬ vs.all (· == x v) = true := fun h => by rw [all, old] at h; contradiction
    simp [StoppingConsensus.decideValue, diff, project, old]

theorem decision_matches_sparse (d : V) (v : Fin n) :
    decision x s g f d v = SparseStopping.decision x s g d f v := by
  simp only [decision, SparseStopping.decision, choice_projects]

def observe (d : V) (t : Nat) (v : Fin n) : Option V :=
  if f+1 ≤ t then decision x s g f d v else none

theorem observation_matches_sparse (d : V) (t : Nat) (v : Fin n) :
    observe x s g f d t v = SparseStopping.observe x s g f d t v := by
  simp only [observe, SparseStopping.observe, decision_matches_sparse]

theorem agreement (d : V) (budget : (StoppingConsensus.events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : decision x s g f d u = some a) (dv : decision x s g f d v = some b) : a = b := by
  rw [decision_matches_sparse] at du dv
  exact SparseStopping.agreement x s g f d budget u v a b du dv

theorem unanimous_validity (d val : V) (all : ∀ v, x v = val) (v : Fin n)
    (alive : live s (f+1) v = true) : decision x s g f d v = some val := by
  rw [decision_matches_sparse]
  exact SparseStopping.unanimous_validity x s g f d val all v alive

/-- A process reaching the deadline observes its one decision at every later
boundary, including if it subsequently stops. Earlier observations are empty. -/
theorem termination (d : V) (v : Fin n) (alive : live s (f+1) v = true) :
    ∃ a, ∀ t, observe x s g f d t v = if f+1 ≤ t then some a else none := by
  exact ⟨StoppingConsensus.decideValue d (values (run x s g f (f+1) v)),
    fun t => by simp [observe, decision, alive]⟩

/-- Send indices at which the sender actively offers a broadcast in this prefix. -/
def offerRounds (T : Nat) (u : Fin n) : List Nat :=
  (List.range T).filter fun t => (offer x s g f t u).isSome

theorem offerRounds_bound (T : Nat) (u : Fin n) : (offerRounds x s g f T u).length ≤ 2 := by
  let rounds := offerRounds x s g f T u
  have nd : rounds.Nodup := (List.nodup_range).filter _
  by_cases pos : ∃ t ∈ rounds, 0 < t
  · obtain ⟨h, mem, ph⟩ := pos
    have val {k} (hk : k ∈ rounds) : ∃ r, offer x s g f k u = some r :=
      Option.isSome_iff_exists.mp (List.mem_filter.mp hk).2
    have subset : rounds ⊆ [0, h] := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | pt
      · simp
      · obtain ⟨p, hp⟩ := val ht
        obtain ⟨q, hq⟩ := val mem
        simp [unique_rebroadcast x s g f pt ph hp hq]
    exact nd.length_le_of_subset subset
  · have subset : rounds ⊆ [0] := by
      intro t ht
      exact List.mem_singleton.mpr (Nat.eq_zero_of_not_pos (fun pt => pos ⟨t, ht, pt⟩))
    exact Nat.le_trans (nd.length_le_of_subset subset) (by decide)

/-- One packet per occupied directed port per round. An empty crash fragment
can keep the entire fan-out of a live offer off the wire. -/
def edgeRounds (T : Nat) (u v : Fin n) : List Nat :=
  (List.range T).filter fun t => (packet x s g f t u v).isSome

theorem edgeRounds_bound (T : Nat) (u v : Fin n) : (edgeRounds x s g f T u v).length ≤ 2 := by
  apply Nat.le_trans _ (offerRounds_bound x s g f T u)
  apply List.Nodup.length_le_of_subset ((List.nodup_range).filter _)
  intro t ht
  obtain ⟨time, got⟩ := List.mem_filter.mp ht
  apply List.mem_filter.mpr
  refine ⟨time, ?_⟩
  change (packet x s g f t u v).isSome = true at got
  rw [packet_eq_offer] at got
  split at got
  · exact got
  · contradiction

def roundMessages (t : Nat) : Nat :=
  ((List.finRange n).flatMap fun u => (List.finRange n).filter fun v =>
    (packet x s g f t u v).isSome).length

def messages : Nat → Nat
  | 0 => 0
  | t+1 => messages t + roundMessages x s g f t

/-- Erasure preserves each occupied port, hence the actual size of every prefix. -/
theorem messages_match_sparse (T : Nat) :
    messages x s g f T = SparseStopping.messages x s g f T := by
  have occupied (t : Nat) (u v : Fin n) :
      (packet x s g f t u v).isSome =
        (SparseStopping.packet s g t (SparseStopping.payload x s g f t) u v).isSome := by
    rw [← packet_projects, Option.isSome_map]
  induction T with
  | zero => rfl
  | succ t ih => simp only [messages, SparseStopping.messages, roundMessages,
      SparseStopping.roundMessages, ih, occupied]

/-- Physical directed nonempty sends, including sends to a stopped receiver.
A local decoration costs zero peer packets. Parent labels contain at most f
process IDs by `offered_parent`. With fixed-width b-bit IDs the name sequence
in a parent of length t uses t*b bits. Framing and the value encoding are separate. -/
theorem messages_bound (T : Nat) : messages x s g f T ≤ 2*n*(n-1) := by
  rw [messages_match_sparse]
  exact SparseStopping.messages_bound x s g f T

end DistributedAlgorithms.OptEIGStop
