import DistributedAlgorithms.TreeConvergecast

namespace DistributedAlgorithms.BFSCompletion

open Synchronous

/-!
# Synchronous BFS with Completion Detection

A single synchronous `Protocol` with a uniform local round clock and a common given
horizon `D`, composing the actual phase algorithms without any global setup oracle:

- Boundaries `0` through `D`: search rounds using `BFS.protocol`; the update at boundary `D`
  also locally initializes `TreeBroadcast.registration` from the updated local `parent`.
- Boundary `D + 1`: one reverse registration round using `TreeBroadcast.registration`; its
  update locally initializes `TreeConvergecast.protocol` from the local BFS `marked`/`parent`
  fields and the updated registration `children` cache.
- Boundaries `D + 2` onward: convergecast rounds using `TreeConvergecast.protocol`.

Every process receives the same depth bound `D` before the execution starts.
-/

/-- Phase-tagged messages exchanged by the single composed protocol. -/
inductive Message (n : Nat) where
  | search
  | registration
  | report (payload : TreeConvergecast.Contributors n)

/-- Local node state: uniform round clock plus the local state of each phase machine. -/
structure State (n : Nat) where
  clock : Nat
  bfs : BFS.State n
  reg : TreeBroadcast.RegistrationState n
  conv : TreeConvergecast.State n

/-- Extract search-phase deliveries from a node's incoming slots. -/
def searchInbox {n : Nat} (inbox : Fin n → Option (Message n)) : Fin n → Option Unit :=
  fun u => match inbox u with
    | some .search => some ()
    | _ => none

/-- Extract registration-phase deliveries from a node's incoming slots. -/
def registrationInbox {n : Nat} (inbox : Fin n → Option (Message n)) : Fin n → Option Unit :=
  fun u => match inbox u with
    | some .registration => some ()
    | _ => none

/-- Extract convergecast return payloads from a node's incoming slots. -/
def convergecastInbox {n : Nat} (inbox : Fin n → Option (Message n)) :
    Fin n → Option (TreeConvergecast.Contributors n) :=
  fun u => match inbox u with
    | some (.report agg) => some agg
    | _ => none

/-- Idle local convergecast setup held before the local transition at boundary `D + 2`. -/
def idleSetup (n : Nat) : TreeConvergecast.Setup n :=
  { marked := false, parent := none, children := fun _ => false }

/-- Observable local completion report at a node. -/
def report {n : Nat} (s : State n) : Option (TreeConvergecast.Contributors n) :=
  s.conv.result

private def advance {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (v : Fin n) (s : State n) (inbox : Fin n → Option (Message n)) : State n :=
  if s.clock ≤ D then
    let bfs' := (BFS.protocol edge root).update v s.bfs (searchInbox inbox)
    let reg' :=
      if s.clock = D then
        (TreeBroadcast.registration edge).init v bfs'.parent
      else
        s.reg
    { s with clock := s.clock + 1, bfs := bfs', reg := reg' }
  else if s.clock = D + 1 then
    let reg' := (TreeBroadcast.registration edge).update v s.reg (registrationInbox inbox)
    let conv' := (TreeConvergecast.protocol edge).init v
      { marked := s.bfs.marked
        parent := s.bfs.parent
        children := reg'.children }
    { s with clock := s.clock + 1, reg := reg', conv := conv' }
  else
    let conv' := (TreeConvergecast.protocol edge).update v s.conv (convergecastInbox inbox)
    { s with clock := s.clock + 1, conv := conv' }

/-- Single synchronous protocol composing BFS, reverse registration, and convergecast
under a uniform local round clock and common given horizon `D`. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D : Nat) :
    Protocol n Unit (State n) (Message n) where
  edge := edge
  init := fun v _ =>
    { clock := 0
      bfs := (BFS.protocol edge root).init v ()
      reg := (TreeBroadcast.registration edge).init v none
      conv := (TreeConvergecast.protocol edge).init v (idleSetup n) }
  send := fun v s dst =>
    if s.clock ≤ D then
      ((BFS.protocol edge root).send v s.bfs dst).map (fun _ => Message.search)
    else if s.clock = D + 1 then
      ((TreeBroadcast.registration edge).send v s.reg dst).map (fun _ => Message.registration)
    else
      ((TreeConvergecast.protocol edge).send v s.conv dst).map Message.report
  update := advance edge root D

private theorem protocol_update {n : Nat} (e : Fin n → Fin n → Bool)
    (r : Fin n) (D : Nat) : (protocol e r D).update = advance e r D := rfl

/-- Configuration of the composed protocol at boundary `t`. -/
abbrev config {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat) :
    Fin n → State n :=
  run (protocol e r D) (fun _ => ()) t

/-! ## Uniform Clock and Phase Deliveries -/

theorem clock_eq {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat) (v : Fin n) :
    (config e r D t v).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (step (protocol e r D) (config e r D t) v).clock = t + 1
    simp only [step, protocol_update, advance]
    rw [ih]
    by_cases h1 : t ≤ D
    · simp [h1]
    · by_cases h2 : t = D + 1
      · rw [ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right h1, ite_eq_right h2]

private theorem map_ite_none {α β : Type} (p : Prop) [Decidable p]
    (f : α → β) (m : Option α) :
    (if p then m.map f else none) = (if p then m else none).map f := by
  split <;> rfl

theorem delivery_search {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D) (u v : Fin n) :
    delivery (protocol e r D) (config e r D t) u v =
      (delivery (BFS.protocol e r) (fun w => (config e r D t w).bfs) u v).map
        (fun _ => Message.search) := by
  have hclk := clock_eq e r D t u
  simp only [delivery, protocol]
  rw [hclk, ite_eq_left ht]
  rw [show (BFS.protocol e r).edge u v = e u v from rfl]
  exact map_ite_none _ _ _

theorem searchInbox_delivery {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D) (v : Fin n) :
    searchInbox (fun u => delivery (protocol e r D) (config e r D t) u v) =
      fun u => delivery (BFS.protocol e r) (fun w => (config e r D t w).bfs) u v := by
  funext u
  simp only [searchInbox, delivery_search e r D t ht u v]
  cases delivery (BFS.protocol e r) (fun w => (config e r D t w).bfs) u v with
  | none => rfl
  | some x => cases x; rfl

theorem delivery_registration {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (u v : Fin n) :
    delivery (protocol e r D) (config e r D (D + 1)) u v =
      (delivery (TreeBroadcast.registration e) (fun w => (config e r D (D + 1) w).reg) u v).map
        (fun _ => Message.registration) := by
  have hclk := clock_eq e r D (D + 1) u
  have hnot : ¬ (D + 1 ≤ D) := by omega
  simp only [delivery, protocol]
  rw [hclk, ite_eq_right hnot, ite_eq_left rfl]
  rw [show (TreeBroadcast.registration e).edge u v = e u v from rfl]
  exact map_ite_none _ _ _

theorem registrationInbox_delivery {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (v : Fin n) :
    registrationInbox (fun u => delivery (protocol e r D) (config e r D (D + 1)) u v) =
      fun u => delivery (TreeBroadcast.registration e)
        (fun w => (config e r D (D + 1) w).reg) u v := by
  funext u
  simp only [registrationInbox, delivery_registration e r D u v]
  cases delivery (TreeBroadcast.registration e) (fun w => (config e r D (D + 1) w).reg) u v with
  | none => rfl
  | some x => cases x; rfl

theorem delivery_convergecast {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : D + 2 ≤ t) (u v : Fin n) :
    delivery (protocol e r D) (config e r D t) u v =
      (delivery (TreeConvergecast.protocol e) (fun w => (config e r D t w).conv) u v).map
        Message.report := by
  have hclk := clock_eq e r D t u
  have h1 : ¬ (t ≤ D) := by omega
  have h2 : t ≠ D + 1 := by omega
  simp only [delivery, protocol]
  rw [hclk, ite_eq_right h1, ite_eq_right h2]
  rw [show (TreeConvergecast.protocol e).edge u v = e u v from rfl]
  exact map_ite_none _ _ _

theorem convergecastInbox_delivery {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : D + 2 ≤ t) (v : Fin n) :
    convergecastInbox (fun u => delivery (protocol e r D) (config e r D t) u v) =
      fun u => delivery (TreeConvergecast.protocol e)
        (fun w => (config e r D t w).conv) u v := by
  funext u
  simp only [convergecastInbox, delivery_convergecast e r D t ht u v]
  cases delivery (TreeConvergecast.protocol e) (fun w => (config e r D t w).conv) u v with
  | none => rfl
  | some _ => rfl

/-! ## Unconditional Phase Projections to Standalone Runs -/

/-- Through boundary `D + 1`, the local BFS field matches the standalone BFS run. -/
theorem bfs_proj_le {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D + 1) :
    (fun v => (config e r D t v).bfs) = run (BFS.protocol e r) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hle : t ≤ D := by omega
    have hprev := ih (by omega)
    funext v
    have hclk := clock_eq e r D t v
    have hprev_v := congrFun hprev v
    change (step (protocol e r D) (config e r D t) v).bfs =
      step (BFS.protocol e r) (run (BFS.protocol e r) (fun _ => ()) t) v
    simp only [step, protocol_update, advance]
    rw [hclk, ite_eq_left hle]
    dsimp only
    rw [searchInbox_delivery e r D t hle v, hprev, hprev_v]

/-- At boundary `D + 1`, registration is initialized from the BFS snapshot at `D + 1`. -/
theorem reg_proj_zero {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    (fun v => (config e r D (D + 1) v).reg) =
      run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0 := by
  funext v
  have hclk := clock_eq e r D D v
  have hstep_bfs :
      (BFS.protocol e r).update v (config e r D D v).bfs
        (searchInbox (fun u => delivery (protocol e r D) (config e r D D) u v)) =
      run (BFS.protocol e r) (fun _ => ()) (D + 1) v := by
    have hprev := bfs_proj_le e r D D (by omega)
    have hprev_v := congrFun hprev v
    change _ = (BFS.protocol e r).update v (run (BFS.protocol e r) (fun _ => ()) D v)
      (fun u => delivery (BFS.protocol e r) (run (BFS.protocol e r) (fun _ => ()) D) u v)
    rw [searchInbox_delivery e r D D (Nat.le_refl D) v, hprev, hprev_v]
  change (step (protocol e r D) (config e r D D) v).reg =
    (TreeBroadcast.registration e).init v (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).parent
  simp only [step, protocol_update, advance]
  rw [hclk, ite_eq_left (Nat.le_refl D)]
  dsimp only
  rw [ite_eq_left rfl, hstep_bfs]

/-- At boundary `D + 2`, registration matches the standalone registration run after one round. -/
theorem reg_proj_one {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    (fun v => (config e r D (D + 2) v).reg) =
      run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 1 := by
  funext v
  have hclk := clock_eq e r D (D + 1) v
  have hnot : ¬ (D + 1 ≤ D) := by omega
  have hprev := reg_proj_zero e r D
  have hprev_v := congrFun hprev v
  change (step (protocol e r D) (config e r D (D + 1)) v).reg =
    step (TreeBroadcast.registration e)
      (run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0) v
  simp only [step, protocol_update, advance]
  rw [hclk, ite_eq_right hnot, ite_eq_left rfl]
  dsimp only
  rw [registrationInbox_delivery e r D v, hprev, hprev_v]

/-- Before boundary `D + 2`, the local convergecast field stays at its idle initialization. -/
theorem conv_idle_before {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D + 1) (v : Fin n) :
    (config e r D t v).conv = (TreeConvergecast.protocol e).init v (idleSetup n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hle : t ≤ D := by omega
    have hclk := clock_eq e r D t v
    change (step (protocol e r D) (config e r D t) v).conv = _
    simp only [step, protocol_update, advance]
    rw [hclk, ite_eq_left hle]
    exact ih (by omega)

/-- No node holds a convergecast report before boundary `D + 2`. -/
theorem report_none_before {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D + 1) (v : Fin n) :
    report (config e r D t v) = none := by
  simp [report, conv_idle_before e r D t ht v, TreeConvergecast.protocol, idleSetup]

/-- At boundary `D + 2`, convergecast is initialized from the local BFS and registration states. -/
theorem conv_proj_zero {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    (fun v => (config e r D (D + 2) v).conv) = TreeConvergecast.config e r (D + 1) 0 := by
  funext v
  have hclk := clock_eq e r D (D + 1) v
  have hnot : ¬ (D + 1 ≤ D) := by omega
  have hbfs := congrFun (bfs_proj_le e r D (D + 1) (Nat.le_refl _)) v
  have hreg_step :
      (TreeBroadcast.registration e).update v (config e r D (D + 1) v).reg
        (registrationInbox (fun u => delivery (protocol e r D) (config e r D (D + 1)) u v)) =
      run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 1 v := by
    have hprev := reg_proj_zero e r D
    have hprev_v := congrFun hprev v
    change _ = (TreeBroadcast.registration e).update v
      (run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0 v)
      (fun u => delivery (TreeBroadcast.registration e)
        (run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0) u v)
    rw [registrationInbox_delivery e r D v, hprev, hprev_v]
  change (step (protocol e r D) (config e r D (D + 1)) v).conv =
    (TreeConvergecast.protocol e).init v
      { marked := (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).marked
        parent := (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).parent
        children := (run (TreeBroadcast.registration e)
          (TreeBroadcast.registrationInput e r (D + 1)) 1 v).children }
  simp only [step, protocol_update, advance]
  rw [hclk, ite_eq_right hnot, ite_eq_left rfl]
  dsimp only
  rw [hbfs, hreg_step]

/-- Starting at boundary `D + 2`, the local convergecast field matches the standalone
convergecast execution on `setupInput e r (D + 1)`. -/
theorem conv_proj {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D k : Nat) :
    (fun v => (config e r D (D + 2 + k) v).conv) = TreeConvergecast.config e r (D + 1) k := by
  induction k with
  | zero => exact conv_proj_zero e r D
  | succ k ih =>
    funext v
    have hclk := clock_eq e r D (D + 2 + k) v
    have h1 : ¬ (D + 2 + k ≤ D) := by omega
    have h2 : D + 2 + k ≠ D + 1 := by omega
    have hge : D + 2 ≤ D + 2 + k := by omega
    have ih_v := congrFun ih v
    change (step (protocol e r D) (config e r D (D + 2 + k)) v).conv =
      step (TreeConvergecast.protocol e) (TreeConvergecast.config e r (D + 1) k) v
    simp only [step, protocol_update, advance]
    rw [hclk, ite_eq_right h1, ite_eq_right h2]
    dsimp only
    rw [convergecastInbox_delivery e r D (D + 2 + k) hge v, ih, ih_v]

/-! ## Snapshot Stability under `CoversReachable` -/

theorem bfs_marked_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) (v : Fin n) :
    (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).marked =
      (run (BFS.protocol e r) (fun _ => ()) D v).marked := by
  cases hm : (run (BFS.protocol e r) (fun _ => ()) D v).marked with
  | true => exact BFS.marked_persistent e r v D hm
  | false =>
    cases hm' : (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).marked with
    | false => rfl
    | true =>
      have hw : Walk e (fun x => x == r) (D + 1) v := (BFS.marked_iff_walk e r (D + 1) v).mp hm'
      have hmD : (run (BFS.protocol e r) (fun _ => ()) D v).marked = true :=
        (BFS.marked_iff_walk e r D v).mpr (cover v ⟨D + 1, hw⟩)
      rw [hm] at hmD
      contradiction

theorem bfs_parent_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) (v : Fin n) :
    (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).parent =
      (run (BFS.protocol e r) (fun _ => ()) D v).parent := by
  cases hm : (run (BFS.protocol e r) (fun _ => ()) D v).marked with
  | true => exact BFS.parent_persistent e r v D hm
  | false =>
    have hm1 : (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).marked = false := by
      rw [bfs_marked_succ_of_cover e r D cover v, hm]
    have hnoneD : (run (BFS.protocol e r) (fun _ => ()) D v).parent = none := by
      cases hp : (run (BFS.protocol e r) (fun _ => ()) D v).parent with
      | none => rfl
      | some _ =>
        have h := TreeBroadcast.parent_some_marked e r v D (by simp [hp])
        rw [hm] at h
        contradiction
    have hnone1 : (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).parent = none := by
      cases hp : (run (BFS.protocol e r) (fun _ => ()) (D + 1) v).parent with
      | none => rfl
      | some _ =>
        have h := TreeBroadcast.parent_some_marked e r v (D + 1) (by rw [hp]; rfl)
        rw [hm1] at h
        contradiction
    rw [hnone1, hnoneD]

theorem registrationInput_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) :
    TreeBroadcast.registrationInput e r (D + 1) = TreeBroadcast.registrationInput e r D := by
  funext v
  exact bfs_parent_succ_of_cover e r D cover v

theorem childPort_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) :
    TreeBroadcast.childPort e r (D + 1) = TreeBroadcast.childPort e r D := by
  funext u v
  simp only [TreeBroadcast.childPort, registrationInput_succ_of_cover e r D cover]

theorem setupInput_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) :
    TreeConvergecast.setupInput e r (D + 1) = TreeConvergecast.setupInput e r D := by
  funext v
  simp only [TreeConvergecast.setupInput, bfs_marked_succ_of_cover e r D cover v,
    registrationInput_succ_of_cover e r D cover, childPort_succ_of_cover e r D cover]

theorem convergecast_config_succ_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D k : Nat) (cover : BFS.CoversReachable e r D) :
    TreeConvergecast.config e r (D + 1) k = TreeConvergecast.config e r D k := by
  simp only [TreeConvergecast.config, setupInput_succ_of_cover e r D cover]

theorem conv_proj_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D k : Nat)
    (cover : BFS.CoversReachable e r D) :
    (fun v => (config e r D (D + 2 + k) v).conv) = TreeConvergecast.config e r D k := by
  rw [conv_proj, convergecast_config_succ_of_cover e r D k cover]

/-! ## Root Completion, Soundness, and Persistence -/

/-- Once any node holds a report, that exact report persists at every later boundary. -/
theorem report_persistent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    {t1 t2 : Nat} (hle : t1 ≤ t2) (v : Fin n) (agg : TreeConvergecast.Contributors n)
    (h : report (config e r D t1 v) = some agg) :
    report (config e r D t2 v) = some agg := by
  have h1 : D + 2 ≤ t1 := by
    by_cases hlt : t1 ≤ D + 1
    · rw [report_none_before e r D t1 hlt v] at h
      contradiction
    · omega
  obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hk1 : (TreeConvergecast.config e r (D + 1) k1 v).result = some agg := by
    have hp := congrFun (conv_proj e r D k1) v
    simpa [report, hp] using h
  have hk2 : (TreeConvergecast.config e r (D + 1) (k1 + d) v).result = some agg :=
    TreeConvergecast.result_persistent e (TreeConvergecast.setupInput e r (D + 1))
      v agg (Nat.le_add_right k1 d) hk1
  have hEq : D + 2 + k1 + d = D + 2 + (k1 + d) := by omega
  rw [hEq]
  have hp2 := congrFun (conv_proj e r D (k1 + d)) v
  simpa [report, hp2] using hk2

/-- At every boundary `t ≥ 2 * D + 2` (including `D = 0`), the root holds a report
containing precisely the reachable vertices. -/
theorem root_complete {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (ht : 2 * D + 2 ≤ t) :
    ∃ agg, report (config e r D t r) = some agg ∧
      ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable e r x := by
  have hge : D + 2 ≤ t := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  have hk : D ≤ k := by omega
  obtain ⟨agg, hres, hiff⟩ := TreeConvergecast.root_convergecast_complete e r D k symm cover hk
  have hp := congrFun (conv_proj_of_cover e r D k cover) r
  refine ⟨agg, ?_, hiff⟩
  simpa [report, hp] using hres

/-- Any report observed at the root at any boundary `t` contains precisely the reachable tags. -/
theorem root_report_iff_reachable {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (agg : TreeConvergecast.Contributors n)
    (h : report (config e r D t r) = some agg) :
    ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable e r x := by
  let t' := max t (2 * D + 2)
  have hpers : report (config e r D t' r) = some agg :=
    report_persistent e r D (Nat.le_max_left t (2 * D + 2)) r agg h
  obtain ⟨agg', hres', hiff'⟩ :=
    root_complete e r D t' symm cover (Nat.le_max_right t (2 * D + 2))
  rw [hpers] at hres'
  cases hres'
  exact hiff'

/-- Completeness and persistence combined: at boundary `2 * D + 2` (including `D = 0`), the root
produces a report of exactly the reachable tags, and that same report persists thereafter. -/
theorem root_complete_persistent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) :
    ∃ agg, (∀ t, 2 * D + 2 ≤ t → report (config e r D t r) = some agg) ∧
      ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable e r x := by
  obtain ⟨agg, hres, hiff⟩ := root_complete e r D (2 * D + 2) symm cover (Nat.le_refl _)
  exact ⟨agg, fun t ht => report_persistent e r D ht r agg hres, hiff⟩

/-! ## Actual Slot Counter Decomposition and Total Message Count -/

private theorem occupied_congr {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x, f x = g x) :
    occupied xs f = occupied xs g :=
  congrArg (occupied xs) (funext h)

private theorem isSome_map {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isSome = o.isSome := by
  cases o <;> rfl

/-- Actual occupied slots in each search round `t ≤ D` match standalone BFS. -/
theorem roundMessages_search {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D) :
    roundMessages (protocol e r D) (config e r D t) =
      roundMessages (BFS.protocol e r) (run (BFS.protocol e r) (fun _ => ()) t) := by
  unfold roundMessages
  apply occupied_congr
  rintro ⟨u, v⟩
  dsimp only
  rw [delivery_search e r D t ht u v, isSome_map, bfs_proj_le e r D t (by omega)]

/-- Actual occupied slots in the registration round `D + 1` match standalone registration. -/
theorem roundMessages_registration {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    roundMessages (protocol e r D) (config e r D (D + 1)) =
      roundMessages (TreeBroadcast.registration e)
        (run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0) := by
  unfold roundMessages
  apply occupied_congr
  rintro ⟨u, v⟩
  dsimp only
  rw [delivery_registration e r D u v, isSome_map, reg_proj_zero e r D]

/-- Actual occupied slots in each convergecast round `D + 2 + k` match standalone convergecast. -/
theorem roundMessages_convergecast {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D k : Nat) :
    roundMessages (protocol e r D) (config e r D (D + 2 + k)) =
      roundMessages (TreeConvergecast.protocol e) (TreeConvergecast.config e r (D + 1) k) := by
  unfold roundMessages
  apply occupied_congr
  rintro ⟨u, v⟩
  dsimp only
  rw [delivery_convergecast e r D (D + 2 + k) (by omega) u v, isSome_map, conv_proj e r D k]

/-- Cumulative actual messages through boundary `t ≤ D + 1` equal standalone BFS messages. -/
theorem messages_search_prefix {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (ht : t ≤ D + 1) :
    messages (protocol e r D) (fun _ => ()) t =
      messages (BFS.protocol e r) (fun _ => ()) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change messages (protocol e r D) (fun _ => ()) t +
        roundMessages (protocol e r D) (config e r D t) =
      messages (BFS.protocol e r) (fun _ => ()) t +
        roundMessages (BFS.protocol e r) (run (BFS.protocol e r) (fun _ => ()) t)
    rw [ih (by omega), roundMessages_search e r D t (by omega)]

/-- Cumulative actual messages at boundary `D + 2` split into search plus registration. -/
theorem messages_at_registration_end {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    messages (protocol e r D) (fun _ => ()) (D + 2) =
      messages (BFS.protocol e r) (fun _ => ()) (D + 1) +
        messages (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 1 := by
  change messages (protocol e r D) (fun _ => ()) (D + 1) +
      roundMessages (protocol e r D) (config e r D (D + 1)) =
    messages (BFS.protocol e r) (fun _ => ()) (D + 1) +
      (0 + roundMessages (TreeBroadcast.registration e)
        (run (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 0))
  rw [Nat.zero_add, messages_search_prefix e r D (D + 1) (Nat.le_refl _),
    roundMessages_registration e r D]

/-- Phase decomposition of the actual cumulative message counter at every boundary `D + 2 + k`:
BFS search rounds, the registration round, and `k` convergecast rounds. -/
theorem messages_phase_decomp {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D k : Nat) :
    messages (protocol e r D) (fun _ => ()) (D + 2 + k) =
      messages (BFS.protocol e r) (fun _ => ()) (D + 1) +
        messages (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 1 +
        messages (TreeConvergecast.protocol e) (TreeConvergecast.setupInput e r (D + 1)) k := by
  induction k with
  | zero =>
    simpa [messages] using messages_at_registration_end e r D
  | succ k ih =>
    change messages (protocol e r D) (fun _ => ()) (D + 2 + k) +
        roundMessages (protocol e r D) (config e r D (D + 2 + k)) =
      messages (BFS.protocol e r) (fun _ => ()) (D + 1) +
        messages (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r (D + 1)) 1 +
        (messages (TreeConvergecast.protocol e) (TreeConvergecast.setupInput e r (D + 1)) k +
          roundMessages (TreeConvergecast.protocol e) (TreeConvergecast.config e r (D + 1) k))
    rw [ih, roundMessages_convergecast e r D k, Nat.add_assoc]

/-- Under `CoversReachable e r D`, the phase decomposition aligns with the `D`-indexed
standalone registration and convergecast runs. -/
theorem messages_phase_decomp_of_cover {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D k : Nat) (cover : BFS.CoversReachable e r D) :
    messages (protocol e r D) (fun _ => ()) (D + 2 + k) =
      messages (BFS.protocol e r) (fun _ => ()) (D + 1) +
        messages (TreeBroadcast.registration e) (TreeBroadcast.registrationInput e r D) 1 +
        messages (TreeConvergecast.protocol e) (TreeConvergecast.setupInput e r D) k := by
  rw [messages_phase_decomp, registrationInput_succ_of_cover e r D cover,
    setupInput_succ_of_cover e r D cover]

/-- Under `CoversReachable e r D` and symmetric links, total actual messages at all
`t ≥ 2 * D + 2` (including `D = 0`) equal reachable directed edges plus twice
`(reachable vertices - 1)`. -/
theorem messages_total {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (ht : 2 * D + 2 ≤ t) :
    messages (protocol e r D) (fun _ => ()) t =
      BFS.reachableEdges e r + 2 * (TreeBroadcast.reachableCount e r - 1) := by
  have hge : D + 2 ≤ t := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
  have hk : D ≤ k := by omega
  rw [messages_phase_decomp_of_cover e r D k cover,
    BFS.messages_eq_reachable_edges e r D (D + 1) cover (Nat.le_refl _),
    TreeBroadcast.registration_messages e r D symm cover,
    TreeConvergecast.messages_from_D e r D k symm cover hk]
  omega

/-- Every round at or after `2 * D + 2` carries zero messages. -/
theorem quiet_from_completion {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D)
    (ht : 2 * D + 2 ≤ t) :
    roundMessages (protocol e r D) (config e r D t) = 0 := by
  have hnow := messages_total e r D t symm cover ht
  have hnext := messages_total e r D (t + 1) symm cover (by omega)
  rw [messages, hnow] at hnext
  dsimp only [config]
  omega

end DistributedAlgorithms.BFSCompletion
