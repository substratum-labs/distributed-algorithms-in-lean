import DistributedAlgorithms.SyncMSTNotify
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace DistributedAlgorithms.SyncMSTReroot

open DistributedAlgorithms.SyncMSTMinimum
  (Forest ValidForest directedPorts nonrootCount
    occupied_congr occupied_eq_zero occupied_flatMap occupied_map sum_map_ite_eq_occupied
    occupied_add_disjoint occupied_eq_one_of_nodup)
open DistributedAlgorithms.SyncMSTJoin

/-!
# Synchronous MST fragment rerooting

Generic multi-source reroot flooding over a reliable edge mask for a simple graph `H`,
together with its specialization to the notification output of `SyncMSTNotify` on
`joinedGraph (parentGraph hF) G D F w`.
-/

/-- Per-node input to reroot flooding: whether this node is a seed and its local port mask. -/
structure Input (n : Nat) where
  seed : Bool
  port : Fin n → Bool

/-- Message carrying a root label and the sender's depth. -/
structure Message (n : Nat) where
  label : Fin n
  depth : Nat
  deriving DecidableEq, Repr

/-- Local state of a node during reroot flooding. -/
structure State (n : Nat) where
  port : Fin n → Bool
  active : Bool
  parent : Option (Fin n)
  label : Option (Fin n)
  depth : Nat

/-- First occupied incoming port in `Fin` order. -/
def firstSender {n : Nat} (inbox : Fin n → Option (Message n)) : Option (Fin n) :=
  (List.finRange n).find? (fun u => (inbox u).isSome)

/-- Initial state: seeds start marked and active at depth `0` with no parent;
all other nodes start unmarked and inactive. -/
def init {n : Nat} (v : Fin n) (inp : Input n) : State n :=
  if inp.seed then
    { port := inp.port
      active := true
      parent := none
      label := some v
      depth := 0 }
  else
    { port := inp.port
      active := false
      parent := none
      label := none
      depth := 0 }

/-- An active node sends once along its installed ports except to its stored parent. -/
def send {n : Nat} (_ : Fin n) (s : State n) (u : Fin n) : Option (Message n) :=
  if s.active && s.port u && decide (s.parent ≠ some u) then
    s.label.map (fun r => { label := r, depth := s.depth })
  else
    none

/-- Marked nodes become quiet and retain their parent, label, and depth.
An unmarked node latches the first incoming message in `Fin` order. -/
def update {n : Nat} (_ : Fin n) (s : State n)
    (inbox : Fin n → Option (Message n)) : State n :=
  match s.label with
  | some _ =>
    { s with active := false }
  | none =>
    match firstSender inbox with
    | none => s
    | some u =>
      match inbox u with
      | none => s
      | some msg =>
        { port := s.port
          active := true
          parent := some u
          label := some msg.label
          depth := msg.depth + 1 }

/-- Generic synchronous multi-source reroot flooding protocol over `edge`. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Synchronous.Protocol n (Input n) (State n) (Message n) where
  edge := edge
  init := init
  send := send
  update := update

/-- Construct per-node reroot inputs from a local port mask and local seed predicate. -/
def rerootInput {n : Nat} (mask : Fin n → Fin n → Bool) (isSeed : Fin n → Bool) :
    Fin n → Input n :=
  fun v => { seed := isSeed v, port := mask v }

/-- Execution of the generic reroot flooding protocol. -/
abbrev runReroot {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) : Fin n → State n :=
  Synchronous.run (protocol edge) input t

/-- Extract a `SyncMSTMinimum.Forest` from a reroot configuration. -/
def extractForest {n : Nat} (s : Fin n → State n) : Forest n where
  parent := fun v => (s v).parent
  label := fun v => (s v).label.getD v
  depth := fun v => (s v).depth

/-- Forest read out at the diameter bound `n - 1`. -/
def rerootForest {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) : Forest n :=
  extractForest (runReroot edge input (n - 1))

/-! ## Helper Lemmas for `firstSender` and `delivery` -/

theorem firstSender_some {n : Nat} {inbox : Fin n → Option (Message n)} {u : Fin n}
    (h : firstSender inbox = some u) : ∃ msg, inbox u = some msg := by
  have hs : (inbox u).isSome = true := List.find?_some (p := fun v => (inbox v).isSome) h
  cases hiu : inbox u with
  | none => simp [hiu] at hs
  | some msg => exact ⟨msg, rfl⟩

theorem firstSender_none {n : Nat} {inbox : Fin n → Option (Message n)}
    (h : firstSender inbox = none) (u : Fin n) : inbox u = none := by
  have hf := List.find?_eq_none.mp
    (show (List.finRange n).find? (fun v => (inbox v).isSome) = none from h)
    u (List.mem_finRange u)
  cases hiu : inbox u with
  | none => rfl
  | some msg => simp [hiu] at hf

theorem delivery_eq_some_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (u v : Fin n) (msg : Message n) :
    Synchronous.delivery (protocol edge) s u v = some msg ↔
      edge u v = true ∧
      (s u).active = true ∧
      (s u).port v = true ∧
      (s u).parent ≠ some v ∧
      ∃ r, (s u).label = some r ∧ msg = { label := r, depth := (s u).depth } := by
  constructor
  · intro h
    by_cases he : edge u v = true
    · by_cases hcond : ((s u).active && (s u).port v &&
          decide ((s u).parent ≠ some v)) = true
      · simp only [Synchronous.delivery, protocol, send, ite_eq_left he, ite_eq_left hcond] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨ha, hp⟩, hpar⟩ := hcond
        cases hl : (s u).label with
        | none => simp [hl] at h
        | some r =>
          simp [hl] at h
          exact ⟨he, ha, hp, hpar, r, rfl, h.symm⟩
      · simp only [Synchronous.delivery, protocol, send, ite_eq_left he, ite_eq_right hcond] at h
        cases h
    · simp [Synchronous.delivery, protocol, he] at h
  · rintro ⟨he, ha, hp, hpar, r, hl, rfl⟩
    unfold Synchronous.delivery protocol send
    simp [he, ha, hp, hpar, hl]

theorem delivery_isSome_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) (u v : Fin n) :
    (Synchronous.delivery (protocol edge) s u v).isSome = true ↔
      edge u v = true ∧
      (s u).active = true ∧
      (s u).port v = true ∧
      (s u).parent ≠ some v ∧
      (s u).label.isSome = true := by
  constructor
  · intro h
    cases hd : Synchronous.delivery (protocol edge) s u v with
    | none => simp [hd] at h
    | some msg =>
      obtain ⟨he, ha, hp, hpar, r, hl, _⟩ := (delivery_eq_some_iff edge s u v msg).mp hd
      exact ⟨he, ha, hp, hpar, by simp [hl]⟩
  · rintro ⟨he, ha, hp, hpar, hl⟩
    cases hlv : (s u).label with
    | none => simp [hlv] at hl
    | some r =>
      have hd := (delivery_eq_some_iff edge s u v { label := r, depth := (s u).depth }).mpr
        ⟨he, ha, hp, hpar, r, hlv, rfl⟩
      simp [hd]

/-! ## Step Characterization and Persistence Invariants -/

theorem round_of_label_some {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) {v r : Fin n} (hl : (s v).label = some r) :
    Synchronous.round (protocol edge) s v = { s v with active := false } := by
  simp [Synchronous.round, Synchronous.step, protocol, update, hl]

theorem round_of_label_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (s : Fin n → State n) {v : Fin n} (hl : (s v).label = none) :
    (Synchronous.round (protocol edge) s v = s v ∧
      ∀ u, Synchronous.delivery (protocol edge) s u v = none) ∨
    (∃ u msg,
      Synchronous.delivery (protocol edge) s u v = some msg ∧
      Synchronous.round (protocol edge) s v =
        { port := (s v).port
          active := true
          parent := some u
          label := some msg.label
          depth := msg.depth + 1 }) := by
  have hround : Synchronous.round (protocol edge) s v =
      update v (s v) (fun u => Synchronous.delivery (protocol edge) s u v) := rfl
  rw [hround]
  simp only [update, hl]
  cases hf : firstSender (fun u => Synchronous.delivery (protocol edge) s u v) with
  | none =>
    exact Or.inl ⟨rfl, firstSender_none hf⟩
  | some u =>
    obtain ⟨msg, hmsg⟩ := firstSender_some hf
    refine Or.inr ⟨u, msg, hmsg, ?_⟩
    simp [hmsg]

theorem run_port {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) (v : Fin n) :
    (runReroot edge input t v).port = (input v).port := by
  induction t with
  | zero =>
    change (init v (input v)).port = (input v).port
    unfold init
    cases (input v).seed <;> rfl
  | succ t ih =>
    cases hl : (runReroot edge input t v).label with
    | some r =>
      have hstep : runReroot edge input (t + 1) v =
          { runReroot edge input t v with active := false } :=
        round_of_label_some edge (runReroot edge input t) hl
      rw [hstep]
      exact ih
    | none =>
      rcases round_of_label_none edge (runReroot edge input t) hl with
        ⟨hstep, _⟩ | ⟨_, _, _, hstep⟩
      · change (Synchronous.round (protocol edge) (runReroot edge input t) v).port = _
        rw [hstep]
        exact ih
      · change (Synchronous.round (protocol edge) (runReroot edge input t) v).port = _
        rw [hstep]
        exact ih

theorem persistent_of_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} (hle : t1 ≤ t2) {v r : Fin n}
    (hl : (runReroot edge input t1 v).label = some r) :
    (runReroot edge input t2 v).label = some r ∧
    (runReroot edge input t2 v).parent = (runReroot edge input t1 v).parent ∧
    (runReroot edge input t2 v).depth = (runReroot edge input t1 v).depth := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact ⟨hl, rfl, rfl⟩
  | succ k ih =>
    have hstep : runReroot edge input (t1 + (k + 1)) v =
        { runReroot edge input (t1 + k) v with active := false } :=
      round_of_label_some edge (runReroot edge input (t1 + k)) ih.1
    rw [hstep]
    exact ih

theorem label_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} (hle : t1 ≤ t2) {v r : Fin n}
    (hl : (runReroot edge input t1 v).label = some r) :
    (runReroot edge input t2 v).label = some r :=
  (persistent_of_le edge input hle hl).1

theorem depth_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} (hle : t1 ≤ t2) {v r : Fin n}
    (hl : (runReroot edge input t1 v).label = some r) :
    (runReroot edge input t2 v).depth = (runReroot edge input t1 v).depth :=
  (persistent_of_le edge input hle hl).2.2

theorem inactive_of_lt {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} (hlt : t1 < t2) {v r : Fin n}
    (hl : (runReroot edge input t1 v).label = some r) :
    (runReroot edge input t2 v).active = false := by
  have ht2 : t2 = (t2 - 1) + 1 := by omega
  have hl' : (runReroot edge input (t2 - 1) v).label = some r :=
    label_persistent edge input (by omega) hl
  rw [ht2]
  have hstep : runReroot edge input ((t2 - 1) + 1) v =
      { runReroot edge input (t2 - 1) v with active := false } :=
    round_of_label_some edge (runReroot edge input (t2 - 1)) hl'
  rw [hstep]

theorem unmarked_spec {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) (v : Fin n)
    (hl : (runReroot edge input t v).label = none) :
    (runReroot edge input t v).active = false ∧
    (runReroot edge input t v).parent = none ∧
    (runReroot edge input t v).depth = 0 := by
  induction t with
  | zero =>
    change (init v (input v)).label = none at hl
    change (init v (input v)).active = false ∧
      (init v (input v)).parent = none ∧
      (init v (input v)).depth = 0
    unfold init at hl ⊢
    cases hs : (input v).seed <;> simp [hs] at hl ⊢
  | succ t ih =>
    cases hlt : (runReroot edge input t v).label with
    | some r =>
      have hstep : runReroot edge input (t + 1) v =
          { runReroot edge input t v with active := false } :=
        round_of_label_some edge (runReroot edge input t) hlt
      rw [hstep] at hl
      simp [hlt] at hl
    | none =>
      rcases round_of_label_none edge (runReroot edge input t) hlt with
        ⟨hstep, _⟩ | ⟨_, _, _, hstep⟩
      · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
        rw [hrun]
        exact ih hlt
      · have hrun : runReroot edge input (t + 1) v = _ := hstep
        rw [hrun] at hl
        cases hl

theorem depth_and_active_invariant {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) :
    (∀ v, (runReroot edge input t v).depth ≤ t) ∧
    (∀ v, (runReroot edge input t v).active = true ↔
      (runReroot edge input t v).label.isSome = true ∧
      (runReroot edge input t v).depth = t) := by
  induction t with
  | zero =>
    constructor
    · intro v
      change (init v (input v)).depth ≤ 0
      unfold init
      cases (input v).seed <;> simp
    · intro v
      change (init v (input v)).active = true ↔
        (init v (input v)).label.isSome = true ∧ (init v (input v)).depth = 0
      unfold init
      cases (input v).seed <;> simp
  | succ t ih =>
    rcases ih with ⟨ih_le, ih_act⟩
    constructor
    · intro v
      cases hl : (runReroot edge input t v).label with
      | some r =>
        have hstep : runReroot edge input (t + 1) v =
            { runReroot edge input t v with active := false } :=
          round_of_label_some edge (runReroot edge input t) hl
        rw [hstep]
        exact Nat.le_trans (ih_le v) (Nat.le_succ t)
      | none =>
        rcases round_of_label_none edge (runReroot edge input t) hl with
          ⟨hstep, _⟩ | ⟨u, msg, hmsg, hstep⟩
        · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
          rw [hrun]
          exact Nat.le_trans (ih_le v) (Nat.le_succ t)
        · have hrun : runReroot edge input (t + 1) v = _ := hstep
          obtain ⟨_, ha, _, _, r, _, rfl⟩ :=
            (delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hmsg
          have hdu : (runReroot edge input t u).depth = t := ((ih_act u).mp ha).2
          rw [hrun]
          simp [hdu]
    · intro v
      cases hl : (runReroot edge input t v).label with
      | some r =>
        have hstep : runReroot edge input (t + 1) v =
            { runReroot edge input t v with active := false } :=
          round_of_label_some edge (runReroot edge input t) hl
        rw [hstep]
        have hle := ih_le v
        constructor
        · intro h
          cases h
        · intro ⟨_, hd⟩
          exact (Nat.ne_of_lt (Nat.lt_succ_of_le hle) hd).elim
      | none =>
        rcases round_of_label_none edge (runReroot edge input t) hl with
          ⟨hstep, _⟩ | ⟨u, msg, hmsg, hstep⟩
        · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
          rw [hrun]
          have hun := unmarked_spec edge input t v hl
          simp [hl, hun.1]
        · have hrun : runReroot edge input (t + 1) v = _ := hstep
          obtain ⟨_, ha, _, _, r, _, rfl⟩ :=
            (delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hmsg
          have hdu : (runReroot edge input t u).depth = t := ((ih_act u).mp ha).2
          rw [hrun]
          simp [hdu]

theorem depth_le_time {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) (v : Fin n) :
    (runReroot edge input t v).depth ≤ t :=
  (depth_and_active_invariant edge input t).1 v

theorem active_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) (t : Nat) (v : Fin n) :
    (runReroot edge input t v).active = true ↔
      (runReroot edge input t v).label.isSome = true ∧
      (runReroot edge input t v).depth = t :=
  (depth_and_active_invariant edge input t).2 v

theorem marked_at_depth {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t : Nat} {v r : Fin n}
    (hl : (runReroot edge input t v).label = some r) :
    (runReroot edge input (runReroot edge input t v).depth v).label = some r := by
  induction t with
  | zero =>
    have hd : (runReroot edge input 0 v).depth = 0 := by
      have hle := depth_le_time edge input 0 v
      omega
    rw [hd]
    exact hl
  | succ t ih =>
    cases hlt : (runReroot edge input t v).label with
    | some r' =>
      have hstep : runReroot edge input (t + 1) v =
          { runReroot edge input t v with active := false } :=
        round_of_label_some edge (runReroot edge input t) hlt
      rw [hstep] at hl ⊢
      have hr : r' = r := Option.some.inj (hlt.symm.trans hl)
      subst hr
      exact ih hlt
    | none =>
      rcases round_of_label_none edge (runReroot edge input t) hlt with
        ⟨hstep, _⟩ | ⟨u, msg, hmsg, hstep⟩
      · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
        rw [hrun] at hl
        rw [hlt] at hl
        cases hl
      · have hrun : runReroot edge input (t + 1) v = _ := hstep
        obtain ⟨_, ha, _, _, ru, _, rfl⟩ :=
          (delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hmsg
        have hdu : (runReroot edge input t u).depth = t := ((active_iff edge input t u).mp ha).2
        have hdv : (runReroot edge input (t + 1) v).depth = t + 1 := by
          rw [hrun]
          simp [hdu]
        rw [hdv]
        exact hl

theorem active_single_shot {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} {v : Fin n}
    (ha1 : (runReroot edge input t1 v).active = true)
    (ha2 : (runReroot edge input t2 v).active = true) :
    t1 = t2 := by
  have ⟨hl1, hd1⟩ := (active_iff edge input t1 v).mp ha1
  have ⟨hl2, hd2⟩ := (active_iff edge input t2 v).mp ha2
  cases hle : Nat.le_total t1 t2 with
  | inl h =>
    cases hlv : (runReroot edge input t1 v).label with
    | none => simp [hlv] at hl1
    | some r =>
      have hdeq := depth_persistent edge input h hlv
      omega
  | inr h =>
    cases hlv : (runReroot edge input t2 v).label with
    | none => simp [hlv] at hl2
    | some r =>
      have hdeq := depth_persistent edge input h hlv
      omega

/-! ## Generic Causal Invariants and Proper-Port / Single-Shot Traffic -/

theorem seed_marked_zero {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {v : Fin n} (hs : (input v).seed = true) :
    (runReroot edge input 0 v).label = some v ∧
    (runReroot edge input 0 v).parent = none ∧
    (runReroot edge input 0 v).depth = 0 ∧
    (runReroot edge input 0 v).active = true := by
  change (init v (input v)).label = some v ∧
    (init v (input v)).parent = none ∧
    (init v (input v)).depth = 0 ∧
    (init v (input v)).active = true
  simp [init, hs]

theorem causal_invariant {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v) (t : Nat) :
    (∀ v r, (runReroot edge input t v).label = some r →
      ((runReroot edge input t v).parent = none ↔ (input v).seed = true) ∧
      ((input v).seed = true → r = v ∧ (runReroot edge input t v).depth = 0) ∧
      ((input r).seed = true ∧ H.Reachable r v)) ∧
    (∀ v p, (runReroot edge input t v).parent = some p →
      H.Adj v p ∧
      (runReroot edge input t p).label = (runReroot edge input t v).label ∧
      (runReroot edge input t p).label.isSome = true ∧
      (runReroot edge input t p).depth + 1 = (runReroot edge input t v).depth) := by
  induction t with
  | zero =>
    constructor
    · intro v r hl
      change (init v (input v)).label = some r at hl
      unfold init at hl
      cases hs : (input v).seed with
      | false =>
        simp [hs] at hl
      | true =>
        simp [hs] at hl
        subst hl
        have h0 := seed_marked_zero edge input hs
        refine ⟨?_, ?_, hs, ⟨SimpleGraph.Walk.nil⟩⟩
        · exact ⟨fun _ => rfl, fun _ => h0.2.1⟩
        · intro _
          exact ⟨rfl, h0.2.2.1⟩
    · intro v p hp
      change (init v (input v)).parent = some p at hp
      unfold init at hp
      cases hs : (input v).seed <;> simp [hs] at hp
  | succ t ih =>
    rcases ih with ⟨ih_lbl, ih_par⟩
    constructor
    · intro v r hl
      cases hlt : (runReroot edge input t v).label with
      | some r' =>
        have hstep : runReroot edge input (t + 1) v =
            { runReroot edge input t v with active := false } :=
          round_of_label_some edge (runReroot edge input t) hlt
        rw [hstep] at hl ⊢
        have hr : r' = r := Option.some.inj (hlt.symm.trans hl)
        subst hr
        exact ih_lbl v r' hlt
      | none =>
        have hns : (input v).seed = false := by
          cases hs : (input v).seed with
          | false => rfl
          | true =>
            have h0 := (seed_marked_zero edge input hs).1
            have ht := label_persistent edge input (Nat.zero_le t) h0
            rw [hlt] at ht
            cases ht
        rcases round_of_label_none edge (runReroot edge input t) hlt with
          ⟨hstep, _⟩ | ⟨u, msg, hmsg, hstep⟩
        · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
          rw [hrun] at hl
          rw [hlt] at hl
          cases hl
        · have hrun : runReroot edge input (t + 1) v = _ := hstep
          obtain ⟨_, _, hpu, _, ru, hlu, rfl⟩ :=
            (delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hmsg
          rw [hrun] at hl ⊢
          simp only [Option.some.injEq] at hl
          subst hl
          have hadj : H.Adj u v := by
            rw [run_port] at hpu
            exact (hport u v).mp hpu
          have ⟨_, _, hseed_ru, hreach_ru⟩ := ih_lbl u ru hlu
          refine ⟨?_, ?_, hseed_ru, hreach_ru.trans ⟨SimpleGraph.Walk.cons hadj .nil⟩⟩
          · simp [hns]
          · intro htrue
            rw [hns] at htrue
            cases htrue
    · intro v p hp
      cases hlt : (runReroot edge input t v).label with
      | some r =>
        have hstep : runReroot edge input (t + 1) v =
            { runReroot edge input t v with active := false } :=
          round_of_label_some edge (runReroot edge input t) hlt
        rw [hstep] at hp ⊢
        have ⟨hadj, hplbl, _, hpdep⟩ := ih_par v p hp
        have hpl : (runReroot edge input t p).label = some r := hplbl.trans hlt
        have hpstep : runReroot edge input (t + 1) p =
            { runReroot edge input t p with active := false } :=
          round_of_label_some edge (runReroot edge input t) hpl
        rw [hpstep]
        exact ⟨hadj, hplbl, by simp [hpl], hpdep⟩
      | none =>
        rcases round_of_label_none edge (runReroot edge input t) hlt with
          ⟨hstep, _⟩ | ⟨u, msg, hmsg, hstep⟩
        · have hrun : runReroot edge input (t + 1) v = runReroot edge input t v := hstep
          rw [hrun] at hp
          have hun := (unmarked_spec edge input t v hlt).2.1
          rw [hun] at hp
          cases hp
        · have hrun : runReroot edge input (t + 1) v = _ := hstep
          obtain ⟨_, _, hpu, _, ru, hlu, rfl⟩ :=
            (delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hmsg
          rw [hrun] at hp ⊢
          simp only [Option.some.injEq] at hp
          subst hp
          have hadj : H.Adj u v := by
            rw [run_port] at hpu
            exact (hport u v).mp hpu
          have hustep : runReroot edge input (t + 1) u =
              { runReroot edge input t u with active := false } :=
            round_of_label_some edge (runReroot edge input t) hlu
          rw [hustep]
          exact ⟨H.adj_symm hadj, hlu, by simp [hlu], rfl⟩

theorem root_iff_label_eq {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    {t : Nat} {v r : Fin n} (hl : (runReroot edge input t v).label = some r) :
    (runReroot edge input t v).parent = none ↔ r = v := by
  have ⟨hpar_seed, hseed_eq, hseed_r, _⟩ := (causal_invariant H edge input hport t).1 v r hl
  constructor
  · intro hpar
    exact (hseed_eq (hpar_seed.mp hpar)).1
  · intro heq
    subst heq
    exact hpar_seed.mpr hseed_r

theorem delivery_implies_proper_port {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    {t : Nat} {u v : Fin n}
    (hdel : (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome = true) :
    H.Adj u v ∧
    (input u).port v = true ∧
    edge u v = true ∧
    (runReroot edge input t u).parent ≠ some v ∧
    (runReroot edge input t u).depth = t := by
  obtain ⟨he, ha, hp, hpar, _⟩ := (delivery_isSome_iff edge (runReroot edge input t) u v).mp hdel
  rw [run_port] at hp
  have hadj : H.Adj u v := (hport u v).mp hp
  have hdu : (runReroot edge input t u).depth = t := ((active_iff edge input t u).mp ha).2
  exact ⟨hadj, hp, he, hpar, hdu⟩

theorem delivery_single_shot {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Input n) {t1 t2 : Nat} {u v1 v2 : Fin n}
    (h1 : (Synchronous.delivery (protocol edge) (runReroot edge input t1) u v1).isSome = true)
    (h2 : (Synchronous.delivery (protocol edge) (runReroot edge input t2) u v2).isSome = true) :
    t1 = t2 := by
  have ha1 := ((delivery_isSome_iff edge (runReroot edge input t1) u v1).mp h1).2.1
  have ha2 := ((delivery_isSome_iff edge (runReroot edge input t2) u v2).mp h2).2.1
  exact active_single_shot edge input ha1 ha2

/-! ## Walk Propagation and Reachability Marking -/

theorem marked_step_adj {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    {t : Nat} {u v : Fin n}
    (hmu : (runReroot edge input t u).label.isSome = true) (hadj : H.Adj u v) :
    (runReroot edge input (t + 1) v).label.isSome = true := by
  cases hlu : (runReroot edge input t u).label with
  | none => simp [hlu] at hmu
  | some r =>
    let d := (runReroot edge input t u).depth
    have hdt : d ≤ t := depth_le_time edge input t u
    have hld : (runReroot edge input d u).label = some r :=
      marked_at_depth edge input hlu
    have hpers := persistent_of_le edge input hdt hld
    have hdd : (runReroot edge input d u).depth = d := hpers.2.2.symm
    have hact : (runReroot edge input d u).active = true :=
      (active_iff edge input d u).mpr ⟨by simp [hld], hdd⟩
    by_cases hpar : (runReroot edge input d u).parent = some v
    · have hvl : (runReroot edge input d v).label = some r := by
        have hpl := ((causal_invariant H edge input hport d).2 u v hpar).2.1
        exact hpl.trans hld
      have hv_next := label_persistent edge input (by omega : d ≤ t + 1) hvl
      rw [hv_next]
      rfl
    · have hdel :
          Synchronous.delivery (protocol edge) (runReroot edge input d) u v =
            some { label := r, depth := d } := by
        apply (delivery_eq_some_iff edge (runReroot edge input d) u v _).mpr
        refine ⟨hedge u v hadj, hact, ?_, hpar, r, hld, ?_⟩
        · rw [run_port]
          exact (hport u v).mpr hadj
        · simp [hdd]
      have hv_d1 : (runReroot edge input (d + 1) v).label.isSome = true := by
        cases hlvd : (runReroot edge input d v).label with
        | some rv =>
          have hstep : runReroot edge input (d + 1) v =
              { runReroot edge input d v with active := false } :=
            round_of_label_some edge (runReroot edge input d) hlvd
          rw [hstep]
          simp [hlvd]
        | none =>
          rcases round_of_label_none edge (runReroot edge input d) hlvd with
            ⟨_, hnone⟩ | ⟨_, msg, _, hstep⟩
          · have hcontra := hnone u
            rw [hdel] at hcontra
            cases hcontra
          · have hrun : runReroot edge input (d + 1) v = _ := hstep
            rw [hrun]
            simp
      cases hlv1 : (runReroot edge input (d + 1) v).label with
      | none => rw [hlv1] at hv_d1; cases hv_d1
      | some rv =>
        have hv_t1 := label_persistent edge input (by omega : d + 1 ≤ t + 1) hlv1
        rw [hv_t1]
        rfl

theorem marked_of_walk {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    {t : Nat} {u v : Fin n} (p : H.Walk u v)
    (hmu : (runReroot edge input t u).label.isSome = true) :
    (runReroot edge input (t + p.length) v).label.isSome = true := by
  induction p generalizing t with
  | nil =>
    simpa using hmu
  | @cons u w v h q ih =>
    have hmw := marked_step_adj H edge input hport hedge hmu h
    have hq := ih hmw
    have hlen : t + 1 + q.length = t + (SimpleGraph.Walk.cons h q).length := by
      simp [SimpleGraph.Walk.length_cons]
      omega
    rwa [hlen] at hq

theorem marked_of_seed_walk {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    {s v : Fin n} (hs : (input s).seed = true) (p : H.Walk s v) :
    (runReroot edge input p.length v).label.isSome = true := by
  have h0 : (runReroot edge input 0 s).label.isSome = true := by
    rw [(seed_marked_zero edge input hs).1]
    rfl
  simpa using marked_of_walk H edge input hport hedge p h0

theorem marked_of_seed_reachable {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    {s v : Fin n} (hs : (input s).seed = true) (hr : H.Reachable s v) :
    (runReroot edge input (n - 1) v).label.isSome = true := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlt : p.length < Fintype.card (Fin n) := hp.length_lt
  rw [Fintype.card_fin] at hlt
  have hle : p.length ≤ n - 1 := by omega
  have hm := marked_of_seed_walk H edge input hport hedge hs p
  cases hlp : (runReroot edge input p.length v).label with
  | none => simp [hlp] at hm
  | some r =>
    have hfinal := label_persistent edge input hle hlp
    simp [hfinal]

/-! ## Generic Main Theorem Under One Seed Per Component -/

theorem marked_of_unique_seed {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (v : Fin n) :
    ∃ r, (runReroot edge input (n - 1) v).label = some r ∧
      H.Reachable v r ∧ (input r).seed = true := by
  obtain ⟨s, ⟨hreach, hs⟩, _⟩ := hseed v
  have hm := marked_of_seed_reachable H edge input hport hedge hs hreach.symm
  cases hl : (runReroot edge input (n - 1) v).label with
  | none => simp [hl] at hm
  | some r =>
    have ⟨_, _, hsr, hrr⟩ := (causal_invariant H edge input hport (n - 1)).1 v r hl
    exact ⟨r, rfl, hrr.symm, hsr⟩

theorem reroot_label_iff {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (v s : Fin n) :
    (rerootForest edge input).label v = s ↔
      H.Reachable v s ∧ (input s).seed = true := by
  obtain ⟨r, hlr, hreach_vr, hseed_r⟩ := marked_of_unique_seed H edge input hport hedge hseed v
  have hfl : (rerootForest edge input).label v = r := by
    simp [rerootForest, extractForest, hlr]
  rw [hfl]
  obtain ⟨s0, hs0, huniq⟩ := hseed v
  have hr_eq : r = s0 := huniq r ⟨hreach_vr, hseed_r⟩
  constructor
  · intro heq
    subst heq
    exact ⟨hreach_vr, hseed_r⟩
  · intro hs
    exact hr_eq.trans (huniq s hs).symm

theorem reroot_label_eq_iff {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (u v : Fin n) :
    (rerootForest edge input).label u = (rerootForest edge input).label v ↔
      H.Reachable u v := by
  have hu := (reroot_label_iff H edge input hport hedge hseed u ((rerootForest edge input).label u)).mp rfl
  have hv := (reroot_label_iff H edge input hport hedge hseed v ((rerootForest edge input).label v)).mp rfl
  constructor
  · intro heq
    rw [heq] at hu
    exact hu.1.trans hv.1.symm
  · intro huv
    exact (reroot_label_iff H edge input hport hedge hseed u ((rerootForest edge input).label v)).mpr
      ⟨huv.trans hv.1, hv.2⟩

theorem reroot_validForest {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true) :
    ValidForest H (n - 1) (rerootForest edge input) where
  depth_le := fun v => depth_le_time edge input (n - 1) v
  root_iff := fun v => by
    obtain ⟨r, hlr, _, _⟩ := marked_of_unique_seed H edge input hport hedge hseed v
    have hfl : (rerootForest edge input).label v = r := by
      simp [rerootForest, extractForest, hlr]
    rw [hfl]
    exact root_iff_label_eq H edge input hport hlr
  parent_adj := fun {v p} hp =>
    ((causal_invariant H edge input hport (n - 1)).2 v p hp).1
  parent_label := fun {v p} hp => by
    obtain ⟨r, hlr, _, _⟩ := marked_of_unique_seed H edge input hport hedge hseed v
    have hpl : (runReroot edge input (n - 1) p).label = some r :=
      (((causal_invariant H edge input hport (n - 1)).2 v p hp).2.1).trans hlr
    simp [rerootForest, extractForest, hlr, hpl]
  parent_depth := fun {v p} hp =>
    ((causal_invariant H edge input hport (n - 1)).2 v p hp).2.2.2

theorem reroot_no_send_after_n {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    {t : Nat} (ht : n - 1 < t) (u v : Fin n) :
    Synchronous.delivery (protocol edge) (runReroot edge input t) u v = none := by
  cases hd : Synchronous.delivery (protocol edge) (runReroot edge input t) u v with
  | none => rfl
  | some msg =>
    exfalso
    have ha := ((delivery_eq_some_iff edge (runReroot edge input t) u v msg).mp hd).2.1
    obtain ⟨r, hlr, _, _⟩ := marked_of_unique_seed H edge input hport hedge hseed u
    have hinact := inactive_of_lt edge input ht hlr
    rw [hinact] at ha
    cases ha

/-! ## Forest Acyclicity and Equality Under `H.IsAcyclic` -/

/-- Generic forest-equality helper: if a valid forest in an acyclic graph `H`
induces the same reachability relation as `H`, then its `parentGraph` equals `H`. -/
theorem parentGraph_eq_of_reachable_eq {n : Nat} {H : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest H D F)
    (hAcyclic : H.IsAcyclic)
    (hreach : ∀ u v : Fin n, F.label u = F.label v ↔ H.Reachable u v) :
    parentGraph hF = H := by
  have hreach_eq : (parentGraph hF).Reachable = H.Reachable := by
    funext u v
    exact propext ((parentGraph_reachable_iff hF).trans (hreach u v))
  have hmax : Maximal (fun K => K ≤ H ∧ K.IsAcyclic) (parentGraph hF) :=
    (SimpleGraph.maximal_isAcyclic_iff_reachable_eq
      (parentGraph_le hF) (hAcyclic.anti (parentGraph_le hF))).2 hreach_eq
  exact le_antisymm (parentGraph_le hF) (hmax.le_of_ge ⟨le_rfl, hAcyclic⟩ (parentGraph_le hF))

theorem reroot_parentGraph_eq {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) :
    parentGraph (reroot_validForest H edge input hport hedge hseed) = H :=
  parentGraph_eq_of_reachable_eq
    (reroot_validForest H edge input hport hedge hseed)
    hAcyclic
    (reroot_label_eq_iff H edge input hport hedge hseed)

theorem reroot_adj_iff_parent {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) (u v : Fin n) :
    H.Adj u v ↔
      (rerootForest edge input).parent u = some v ∨
      (rerootForest edge input).parent v = some u := by
  have heq := reroot_parentGraph_eq H edge input hport hedge hseed hAcyclic
  rw [← heq]
  exact parentGraph_adj (reroot_validForest H edge input hport hedge hseed)

/-! ## Exact Occupied Slot Accounting Under Acyclicity -/

theorem reroot_delivery_isSome_iff {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) (t : Nat) (u v : Fin n) :
    (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome = true ↔
      (rerootForest edge input).parent v = some u ∧
      t = (rerootForest edge input).depth u := by
  have hF := reroot_validForest H edge input hport hedge hseed
  constructor
  · intro hdel
    obtain ⟨hadj, _, _, hpar, hdu⟩ :=
      delivery_implies_proper_port H edge input hport hdel
    have ht_le : t ≤ n - 1 := by
      by_contra hgt
      have hlt : n - 1 < t := by omega
      have hnone := reroot_no_send_after_n H edge input hport hedge hseed hlt u v
      simp [hnone] at hdel
    have hlu_isSome := ((delivery_isSome_iff edge (runReroot edge input t) u v).mp hdel).2.2.2.2
    cases hlu : (runReroot edge input t u).label with
    | none => simp [hlu] at hlu_isSome
    | some ru =>
      have hpers := persistent_of_le edge input ht_le hlu
      have hpar_final : (rerootForest edge input).parent u ≠ some v := by
        change (runReroot edge input (n - 1) u).parent ≠ some v
        rw [hpers.2.1]
        exact hpar
      have hdep_final : (rerootForest edge input).depth u = t := by
        change (runReroot edge input (n - 1) u).depth = t
        rw [hpers.2.2]
        exact hdu
      rcases (reroot_adj_iff_parent H edge input hport hedge hseed hAcyclic u v).mp hadj with
        huv | hvu
      · exact False.elim (hpar_final huv)
      · exact ⟨hvu, hdep_final.symm⟩
  · rintro ⟨hpv, rfl⟩
    have hadj : H.Adj u v := H.adj_symm (hF.parent_adj hpv)
    have hdep_u : (rerootForest edge input).depth u ≤ n - 1 := hF.depth_le u
    obtain ⟨ru, hlu, _, _⟩ := marked_of_unique_seed H edge input hport hedge hseed u
    have hld : (runReroot edge input ((rerootForest edge input).depth u) u).label = some ru :=
      marked_at_depth edge input hlu
    have hpers := persistent_of_le edge input hdep_u hld
    have hdu : (runReroot edge input ((rerootForest edge input).depth u) u).depth =
        (rerootForest edge input).depth u := hpers.2.2.symm
    have hact : (runReroot edge input ((rerootForest edge input).depth u) u).active = true :=
      (active_iff edge input ((rerootForest edge input).depth u) u).mpr ⟨by simp [hld], hdu⟩
    have hpar_ne : (runReroot edge input ((rerootForest edge input).depth u) u).parent ≠ some v := by
      intro hpu
      have hpu_final : (rerootForest edge input).parent u = some v := by
        change (runReroot edge input (n - 1) u).parent = some v
        rw [hpers.2.1]
        exact hpu
      have hd1 := hF.parent_depth hpv
      have hd2 := hF.parent_depth hpu_final
      omega
    apply (delivery_isSome_iff edge (runReroot edge input ((rerootForest edge input).depth u)) u v).mpr
    refine ⟨hedge u v hadj, hact, ?_, hpar_ne, by simp [hld]⟩
    rw [run_port]
    exact (hport u v).mpr hadj

theorem reroot_no_send_ge {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) {t : Nat} (ht : n - 1 ≤ t) (u v : Fin n) :
    Synchronous.delivery (protocol edge) (runReroot edge input t) u v = none := by
  cases hd : Synchronous.delivery (protocol edge) (runReroot edge input t) u v with
  | none => rfl
  | some msg =>
    exfalso
    have hF := reroot_validForest H edge input hport hedge hseed
    have ⟨hpv, hteq⟩ :=
      (reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic t u v).mp (by simp [hd])
    have hd1 := hF.parent_depth hpv
    have hd2 := hF.depth_le v
    omega

theorem reroot_reverse_silent {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) {u v : Fin n}
    (hpv : (rerootForest edge input).parent v = some u) (t : Nat) :
    Synchronous.delivery (protocol edge) (runReroot edge input t) v u = none := by
  cases hd : Synchronous.delivery (protocol edge) (runReroot edge input t) v u with
  | none => rfl
  | some msg =>
    exfalso
    have hF := reroot_validForest H edge input hport hedge hseed
    have hpu :=
      ((reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic t v u).mp (by simp [hd])).1
    have hd1 := hF.parent_depth hpv
    have hd2 := hF.parent_depth hpu
    omega

theorem reroot_edge_unique_direction {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) {u v : Fin n} (hadj : H.Adj u v) :
    ((∃! t, t < n - 1 ∧
        (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome = true) ∧
      (∀ t, Synchronous.delivery (protocol edge) (runReroot edge input t) v u = none)) ∨
    ((∃! t, t < n - 1 ∧
        (Synchronous.delivery (protocol edge) (runReroot edge input t) v u).isSome = true) ∧
      (∀ t, Synchronous.delivery (protocol edge) (runReroot edge input t) u v = none)) := by
  have hF := reroot_validForest H edge input hport hedge hseed
  rcases (reroot_adj_iff_parent H edge input hport hedge hseed hAcyclic u v).mp hadj with
    hpu | hpv
  · right
    refine ⟨⟨(rerootForest edge input).depth v, ⟨?_, ?_⟩, ?_⟩,
      reroot_reverse_silent H edge input hport hedge hseed hAcyclic hpu⟩
    · have hd1 := hF.parent_depth hpu
      have hd2 := hF.depth_le u
      omega
    · exact (reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic _ v u).mpr
        ⟨hpu, rfl⟩
    · intro t ⟨_, hsend⟩
      exact ((reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic t v u).mp hsend).2
  · left
    refine ⟨⟨(rerootForest edge input).depth u, ⟨?_, ?_⟩, ?_⟩,
      reroot_reverse_silent H edge input hport hedge hseed hAcyclic hpv⟩
    · have hd1 := hF.parent_depth hpv
      have hd2 := hF.depth_le v
      omega
    · exact (reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic _ u v).mpr
        ⟨hpv, rfl⟩
    · intro t ⟨_, hsend⟩
      exact ((reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic t u v).mp hsend).2

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun a => (ys.map (fun b => f a b)).sum)).sum =
    (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add]

theorem reroot_roundMessages_eq {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) (t : Nat) :
    Synchronous.roundMessages (protocol edge) (runReroot edge input t) =
      Synchronous.occupied (List.finRange n)
        (fun v => ((rerootForest edge input).parent v).isSome &&
          decide ((rerootForest edge input).depth v = t + 1)) := by
  have hF := reroot_validForest H edge input hport hedge hseed
  have hdeliv := reroot_delivery_isSome_iff H edge input hport hedge hseed hAcyclic
  have h1 :
      Synchronous.roundMessages (protocol edge) (runReroot edge input t) =
        ((List.finRange n).map (fun u =>
          ((List.finRange n).map (fun v =>
            if (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome
            then 1 else 0)).sum)).sum := by
    unfold Synchronous.roundMessages
    rw [occupied_flatMap]
    congr 1
    congr 1
    funext u
    rw [occupied_map, ← sum_map_ite_eq_occupied]
  rw [h1, sum_swap, ← sum_map_ite_eq_occupied]
  congr 1
  congr 1
  funext v
  rw [sum_map_ite_eq_occupied]
  cases hpv : (rerootForest edge input).parent v with
  | none =>
    have hzero :
        Synchronous.occupied (List.finRange n)
          (fun u => (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome) = 0 := by
      apply occupied_eq_zero
      intro u _
      cases hs : (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome with
      | false => rfl
      | true =>
        have hcontra := ((hdeliv t u v).mp hs).1
        rw [hpv] at hcontra
        cases hcontra
    simp [hzero]
  | some p =>
    have hdp : (rerootForest edge input).depth p + 1 = (rerootForest edge input).depth v :=
      hF.parent_depth hpv
    by_cases hdv : (rerootForest edge input).depth v = t + 1
    · have hcongr :
          Synchronous.occupied (List.finRange n)
            (fun u => (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome) =
          Synchronous.occupied (List.finRange n) (fun u => decide (u = p)) := by
        apply occupied_congr
        intro u _
        by_cases hup : u = p
        · subst hup
          have hsend :
              (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome = true :=
            (hdeliv t u v).mpr ⟨hpv, by omega⟩
          simp [hsend]
        · have hnosend :
              (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome = false := by
            cases hs : (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome with
            | false => rfl
            | true =>
              exfalso
              have hpv' := ((hdeliv t u v).mp hs).1
              exact hup (Option.some.inj (hpv'.symm.trans hpv))
          simp [hnosend, hup]
      rw [hcongr]
      simp only [eq_comm (b := p)]
      rw [occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange p)]
      simp [hdv]
    · have hzero :
          Synchronous.occupied (List.finRange n)
            (fun u => (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome) = 0 := by
        apply occupied_eq_zero
        intro u _
        cases hs : (Synchronous.delivery (protocol edge) (runReroot edge input t) u v).isSome with
        | false => rfl
        | true =>
          exfalso
          have ⟨hpv', hteq⟩ := (hdeliv t u v).mp hs
          have hup : u = p := Option.some.inj (hpv'.symm.trans hpv)
          subst hup
          omega
      simp [hzero, hdv]

theorem reroot_messages_eq_occupied_le {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) (T : Nat) :
    Synchronous.messages (protocol edge) input T =
      Synchronous.occupied (List.finRange n)
        (fun v => ((rerootForest edge input).parent v).isSome &&
          decide ((rerootForest edge input).depth v ≤ T)) := by
  have hF := reroot_validForest H edge input hport hedge hseed
  induction T with
  | zero =>
    symm
    apply occupied_eq_zero
    intro v _
    cases hp : (rerootForest edge input).parent v with
    | none => simp
    | some p =>
      have hd := hF.parent_depth hp
      have hne : ¬ ((rerootForest edge input).depth v ≤ 0) := by omega
      simp [hne]
  | succ T ih =>
    simp only [Synchronous.messages]
    rw [ih, reroot_roundMessages_eq H edge input hport hedge hseed hAcyclic T]
    rw [occupied_add_disjoint]
    · apply occupied_congr
      intro v _
      cases hp : ((rerootForest edge input).parent v).isSome with
      | false => simp
      | true =>
        by_cases hle : (rerootForest edge input).depth v ≤ T
        · have hle' : (rerootForest edge input).depth v ≤ T + 1 := by omega
          simp [hle, hle']
        · by_cases heq : (rerootForest edge input).depth v = T + 1
          · have hle' : (rerootForest edge input).depth v ≤ T + 1 := by omega
            simp [heq]
          · have hle' : ¬ ((rerootForest edge input).depth v ≤ T + 1) := by omega
            simp [hle, heq, hle']
    · intro v _ h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨⟨_, hle⟩, _, heq⟩
      omega

theorem reroot_messages_eq_nonrootCount {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) {T : Nat} (hT : n - 1 ≤ T) :
    Synchronous.messages (protocol edge) input T =
      nonrootCount (rerootForest edge input) := by
  have hF := reroot_validForest H edge input hport hedge hseed
  rw [reroot_messages_eq_occupied_le H edge input hport hedge hseed hAcyclic T]
  unfold nonrootCount
  apply occupied_congr
  intro v _
  have hle : (rerootForest edge input).depth v ≤ T := Nat.le_trans (hF.depth_le v) hT
  simp [hle]

theorem reroot_messages_le_n {n : Nat} (H : SimpleGraph (Fin n))
    (edge : Fin n → Fin n → Bool) (input : Fin n → Input n)
    (hport : ∀ u v, (input u).port v = true ↔ H.Adj u v)
    (hedge : ∀ u v, H.Adj u v → edge u v = true)
    (hseed : ∀ v : Fin n, ∃! s : Fin n, H.Reachable v s ∧ (input s).seed = true)
    (hAcyclic : H.IsAcyclic) (T : Nat) :
    Synchronous.messages (protocol edge) input T ≤ n := by
  rw [reroot_messages_eq_occupied_le H edge input hport hedge hseed hAcyclic T]
  simpa [List.length_finRange] using Synchronous.occupied_le (List.finRange n)
    (fun v => ((rerootForest edge input).parent v).isSome &&
      decide ((rerootForest edge input).depth v ≤ T))

/-! ## Continuation From `SyncMSTNotify` on `joinedGraph` -/

section Continuation

variable {W : Type} [LinearOrder W]

/-- Local port mask supplied by the `SyncMSTNotify` phase at boundary `D + 1`. -/
def joinedMask {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (u v : Fin n) : Bool :=
  SyncMSTNotify.localPort u (SyncMSTNotify.runNotify G D F w (D + 1) u) v

/-- Reroot input supplied locally by each vertex's final `SyncMSTNotify` state. -/
def joinedInput {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Fin n → Input n :=
  rerootInput (joinedMask G D F w) (SyncMSTNotify.seed G D F w)

/-- Real continuation: reroot flooding started from `SyncMSTNotify` seeds and installed ports. -/
abbrev runJoined {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) : Fin n → State n :=
  runReroot (joinedMask G D F w) (joinedInput G D F w) t

/-- Rerooted forest extracted after `n - 1` rounds of the real continuation. -/
def joinedForest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Forest n :=
  rerootForest (joinedMask G D F w) (joinedInput G D F w)

/-- The locally installed port mask matches adjacency in `joinedGraph (parentGraph hF) G D F w`. -/
theorem joinedMask_iff_joinedGraph_adj {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (u v : Fin n) :
    joinedMask G D F w u v = true ↔
      (joinedGraph (parentGraph hF) G D F w).Adj u v :=
  SyncMSTNotify.localPort_iff_joinedGraph_adj hF w u v

/-- Every component of `joinedGraph (parentGraph hF) G D F w` has a unique local seed. -/
theorem joined_existsUnique_seed {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! s : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v s ∧
      (joinedInput G D F w s).seed = true :=
  SyncMSTNotify.existsUnique_seed_local hF w connected hnotSingle distinct v

theorem joined_validForest {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet) :
    ValidForest (joinedGraph (parentGraph hF) G D F w) (n - 1) (joinedForest G D F w) :=
  reroot_validForest
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)

theorem joined_label_iff {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v s : Fin n) :
    (joinedForest G D F w).label v = s ↔
      (joinedGraph (parentGraph hF) G D F w).Reachable v s ∧
      SyncMSTNotify.seed G D F w s = true :=
  reroot_label_iff
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    v s

theorem joined_label_eq_iff {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (u v : Fin n) :
    (joinedForest G D F w).label u = (joinedForest G D F w).label v ↔
      (joinedGraph (parentGraph hF) G D F w).Reachable u v :=
  reroot_label_eq_iff
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    u v

theorem joined_parentGraph_eq [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF)) :
    parentGraph (joined_validForest hF w connected hnotSingle distinct) =
      joinedGraph (parentGraph hF) G D F w := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_parentGraph_eq
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic

theorem joined_delivery_isSome_iff [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    (t : Nat) (u v : Fin n) :
    (Synchronous.delivery (protocol (joinedMask G D F w))
        (runJoined G D F w t) u v).isSome = true ↔
      (joinedForest G D F w).parent v = some u ∧
      t = (joinedForest G D F w).depth u := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_delivery_isSome_iff
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic t u v

theorem joined_no_send_ge [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    {t : Nat} (ht : n - 1 ≤ t) (u v : Fin n) :
    Synchronous.delivery (protocol (joinedMask G D F w))
      (runJoined G D F w t) u v = none := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_no_send_ge
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic ht u v

theorem joined_edge_unique_direction [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    {u v : Fin n} (hadj : (joinedGraph (parentGraph hF) G D F w).Adj u v) :
    ((∃! t, t < n - 1 ∧
        (Synchronous.delivery (protocol (joinedMask G D F w))
          (runJoined G D F w t) u v).isSome = true) ∧
      (∀ t, Synchronous.delivery (protocol (joinedMask G D F w))
        (runJoined G D F w t) v u = none)) ∨
    ((∃! t, t < n - 1 ∧
        (Synchronous.delivery (protocol (joinedMask G D F w))
          (runJoined G D F w t) v u).isSome = true) ∧
      (∀ t, Synchronous.delivery (protocol (joinedMask G D F w))
        (runJoined G D F w t) u v = none)) := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_edge_unique_direction
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic hadj

theorem joined_messages_eq_nonrootCount [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    {T : Nat} (hT : n - 1 ≤ T) :
    Synchronous.messages (protocol (joinedMask G D F w)) (joinedInput G D F w) T =
      nonrootCount (joinedForest G D F w) := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_messages_eq_nonrootCount
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic hT

theorem joined_messages_le_n [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF))
    (T : Nat) :
    Synchronous.messages (protocol (joinedMask G D F w)) (joinedInput G D F w) T ≤ n := by
  have hAcyclic : (joinedGraph (parentGraph hF) G D F w).IsAcyclic :=
    (parentGraph_joined_forest_and_minimum connected distinct hF priorCertified).2.1
  exact reroot_messages_le_n
    (joinedGraph (parentGraph hF) G D F w)
    (joinedMask G D F w)
    (joinedInput G D F w)
    (joinedMask_iff_joinedGraph_adj hF w)
    (fun u v h => (joinedMask_iff_joinedGraph_adj hF w u v).mpr h)
    (joined_existsUnique_seed hF w connected hnotSingle distinct)
    hAcyclic T

theorem joined_rerooted_forest_and_minimum [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (priorCertified : GHS.HasLightestCuts G w (parentGraph hF)) :
    let hF' := joined_validForest hF w connected hnotSingle distinct
    GHS.HasLightestCuts G w (parentGraph hF') ∧
      (parentGraph hF').IsAcyclic ∧
      ((parentGraph hF').Connected → GHS.IsMinimumTree G w (parentGraph hF')) := by
  dsimp only
  rw [joined_parentGraph_eq hF w connected hnotSingle distinct priorCertified]
  exact parentGraph_joined_forest_and_minimum connected distinct hF priorCertified

end Continuation

end DistributedAlgorithms.SyncMSTReroot
