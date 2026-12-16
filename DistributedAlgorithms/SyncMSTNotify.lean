import DistributedAlgorithms.SyncMSTRoots

namespace DistributedAlgorithms.SyncMSTNotify

open DistributedAlgorithms.SyncMSTMinimum
  (Candidate Forest ValidForest edgeMask runPhase selected selected_sound
   selectedGraph selectedGraph_adj nonrootCount
   occupied_congr occupied_eq_zero occupied_flatMap occupied_map
   sum_map_ite_eq_occupied occupied_add_disjoint occupied_eq_one_of_nodup)
open DistributedAlgorithms.SyncMSTJoin
open DistributedAlgorithms.SyncMSTRoots

/-!
# Synchronous MST Selection Notification and Local Seed Detection

Continues `SyncMSTMinimum` locally from boundary `D + 1` as a
`Synchronous.Protocol` over the same bidirectional graph `G`.

1. Each node initializes from its own final state of `SyncMSTMinimum`
   (`parent`, `depth`, and `best` only if it is an old root) together with
   child-port flags reconstructed solely from its own received upward report
   envelopes during clocks `1` through `D`.
2. During clocks `t < D`, each node at `t = depth v` broadcasts the fragment's
   optional selected candidate once to every registered old child; each child
   latches the report from its parent at its depth boundary.
3. At clock `D` (including `D = 0`), a node whose latched candidate has it as
   source sends the candidate to the chosen destination only; at boundary
   `D + 1`, each node records incoming crossing candidates indexed by physical
   sender.
4. At boundary `D + 1`, the locally installed ports agree with
   `joinedGraph (parentGraph hF) G D F w`, and each node computes
   `isSeedBool` locally via `isSeedReport`, lifting `existsUnique_seedBool`.
-/

/-! ## Local Continuation Protocol -/

/-- Local per-node initialization data at boundary `D + 1` of the minimum phase. -/
structure Input (n : Nat) (W : Type) where
  parent : Option (Fin n)
  depth : Nat
  isChild : Fin n → Bool
  rootBest : Option (Candidate n W)

/-- Tagged messages separating old-tree downcast broadcasts from crossing notifications. -/
inductive Msg (n : Nat) (W : Type) where
  | downcast (cand : Option (Candidate n W))
  | cross (cand : Candidate n W)
  deriving DecidableEq

/-- Local process state for the notification phase. -/
structure State (n : Nat) (W : Type) where
  clock : Nat
  parent : Option (Fin n)
  depth : Nat
  isChild : Fin n → Bool
  rootBest : Option (Candidate n W)
  report : Option (Candidate n W)
  received : Fin n → Option (Candidate n W)

/-- Recognizes an upward report envelope (even with empty payload `none`). -/
def isReportMsg {n : Nat} {W : Type} : Option (SyncMSTMinimum.Msg n W) → Bool
  | some (SyncMSTMinimum.Msg.report _) => true
  | _ => false

/-- Local initialization adapter reconstructing registered child ports from a node's
own received upward report envelopes during clocks `1` through `D`. -/
def childFromTrace {n : Nat} {W : Type} (D : Nat)
    (inboxes : Nat → Fin n → Option (SyncMSTMinimum.Msg n W)) (u : Fin n) : Bool :=
  (List.range D).any (fun t => isReportMsg (inboxes (t + 1) u))

/-- Local initialization adapter from a node's own final state of `SyncMSTMinimum`
and its own prior inbox trace. -/
def initFromMinimum {n : Nat} {W : Type} (D : Nat)
    (finalState : SyncMSTMinimum.State n W)
    (inboxes : Nat → Fin n → Option (SyncMSTMinimum.Msg n W)) : Input n W where
  parent := finalState.parent
  depth := finalState.depth
  isChild := childFromTrace D inboxes
  rootBest := if finalState.parent = none then finalState.best else none

@[simp] private def downcastOr {n : Nat} {W : Type}
    (previous : Option (Candidate n W)) : Option (Msg n W) → Option (Candidate n W)
  | some (Msg.downcast cand) => cand
  | _ => previous

@[simp] private def crossCandidate {n : Nat} {W : Type} :
    Option (Msg n W) → Option (Candidate n W)
  | some (Msg.cross cand) => some cand
  | _ => none

/-- The synchronous notification protocol continuing after `SyncMSTMinimum`. -/
def protocol {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat) :
    Synchronous.Protocol n (Input n W) (State n W) (Msg n W) where
  edge := edge
  init := fun _ inp =>
    { clock := 0
      parent := inp.parent
      depth := inp.depth
      isChild := inp.isChild
      rootBest := inp.rootBest
      report := if inp.parent = none ∧ inp.depth = 0 then inp.rootBest else none
      received := fun _ => none }
  send := fun v st recipient =>
    if st.clock < D then
      if st.clock = st.depth ∧ st.isChild recipient = true then
        some (Msg.downcast st.report)
      else
        none
    else if st.clock = D then
      match st.report with
      | some c =>
        if c.src = v ∧ c.dst = recipient then some (Msg.cross c) else none
      | none => none
    else
      none
  update := fun _ st inbox =>
    let nextReport :=
      if st.clock < D then
        if st.clock + 1 = st.depth then
          match st.parent with
          | none => st.rootBest
          | some p =>
            downcastOr st.report (inbox p)
        else
          st.report
      else
        st.report
    let nextReceived :=
      if st.clock = D then
        fun u =>
          crossCandidate (inbox u)
      else
        st.received
    { st with
      clock := st.clock + 1
      report := nextReport
      received := nextReceived }

/-- Local seed computation reading only vertex `v`'s own final notification state. -/
def seedLocal {n : Nat} {W : Type} (v : Fin n) (st : State n W) : Bool :=
  match st.report with
  | none => false
  | some c => isSeedReport v (some c) (st.received c.dst)

/-- Executable local check for whether `u` is one of `v`'s installed tree ports
(old parent, registered old child, outgoing selected endpoint, or incoming selection sender). -/
def localPort {n : Nat} {W : Type} (v : Fin n) (st : State n W) (u : Fin n) : Bool :=
  decide (st.parent = some u) ||
  st.isChild u ||
  (match st.report with
   | some c => decide (c.src = v ∧ c.dst = u)
   | none => false) ||
  (st.received u).isSome

/-! ## Generic State Projection Invariants -/

theorem run_clock {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Synchronous.run (protocol edge D) inp t v).clock + 1 = t + 1
    exact congrArg (· + 1) ih

theorem run_parent {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).parent = (inp v).parent := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Synchronous.run (protocol edge D) inp t v).parent = (inp v).parent
    exact ih

theorem run_depth {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).depth = (inp v).depth := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Synchronous.run (protocol edge D) inp t v).depth = (inp v).depth
    exact ih

theorem run_isChild {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).isChild = (inp v).isChild := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Synchronous.run (protocol edge D) inp t v).isChild = (inp v).isChild
    exact ih

theorem run_rootBest {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).rootBest = (inp v).rootBest := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Synchronous.run (protocol edge D) inp t v).rootBest = (inp v).rootBest
    exact ih

/-! ## Executable Continuation API and Child-Port Registration -/

variable {W : Type} [LinearOrder W]

/-- Local continuation inputs built at each node from `SyncMSTMinimum` boundary `D + 1`
and that node's own prior inbox trace. -/
def notifyInput {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) : Input n W :=
  initFromMinimum D
    (runPhase G D F w (D + 1) v)
    (fun k u =>
      Synchronous.delivery (SyncMSTMinimum.protocol (edgeMask G) D)
        (runPhase G D F w k) u v)

/-- Execution of the synchronous notification phase starting at boundary `D + 1`
of `SyncMSTMinimum`. -/
abbrev runNotify {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) : Fin n → State n W :=
  Synchronous.run (protocol (edgeMask G) D) (notifyInput G D F w) t

/-- Executable local seed decision reading only vertex `v`'s final local state at `D + 1`. -/
def seed {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) : Bool :=
  seedLocal v (runNotify G D F w (D + 1) v)

theorem notifyInput_parent {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) :
    (notifyInput G D F w v).parent = F.parent v :=
  SyncMSTMinimum.run_parent (edgeMask G) D (SyncMSTMinimum.forestInput F w) (D + 1) v

theorem notifyInput_depth {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) :
    (notifyInput G D F w v).depth = F.depth v :=
  SyncMSTMinimum.run_depth (edgeMask G) D (SyncMSTMinimum.forestInput F w) (D + 1) v

theorem notifyInput_rootBest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (v : Fin n) :
    (notifyInput G D F w v).rootBest =
      if F.parent v = none then selected G D F w v else none := by
  unfold notifyInput initFromMinimum
  dsimp only
  rw [SyncMSTMinimum.run_parent (edgeMask G) D (SyncMSTMinimum.forestInput F w) (D + 1) v]
  rfl

/-- Child-port flags reconstructed from the prior inbox trace during clocks `1..D`
agree exactly with the old parent relation. -/
theorem notifyInput_isChild_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) :
    (notifyInput G D F w v).isChild u = true ↔ F.parent u = some v := by
  unfold notifyInput initFromMinimum childFromTrace
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨t, _, hrep⟩
    rw [SyncMSTMinimum.delivery_succ hF w t u v] at hrep
    by_cases hcond : F.parent u = some v ∧ t + 1 = 1 + D - F.depth u
    · exact hcond.1
    · rw [ite_eq_right hcond] at hrep
      cases hrep
  · intro hpu
    have hdu : F.depth v + 1 = F.depth u := hF.parent_depth hpu
    have hle : F.depth u ≤ D := hF.depth_le u
    have hpos : 0 < F.depth u := by omega
    have hslot : 1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ D := by omega
    refine ⟨D - F.depth u, by omega, ?_⟩
    rw [SyncMSTMinimum.delivery_succ hF w (D - F.depth u) u v]
    have ht : D - F.depth u + 1 = 1 + D - F.depth u := by omega
    rw [ite_eq_left ⟨hpu, ht⟩]
    rfl

theorem runNotify_clock {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) :
    (runNotify G D F w t v).clock = t :=
  run_clock (edgeMask G) D (notifyInput G D F w) t v

theorem runNotify_parent {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) :
    (runNotify G D F w t v).parent = F.parent v := by
  rw [run_parent, notifyInput_parent]

theorem runNotify_depth {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) :
    (runNotify G D F w t v).depth = F.depth v := by
  rw [run_depth, notifyInput_depth]

theorem runNotify_isChild_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (v u : Fin n) :
    (runNotify G D F w t v).isChild u = true ↔ F.parent u = some v := by
  rw [run_isChild, notifyInput_isChild_iff hF]

theorem runNotify_rootBest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) :
    (runNotify G D F w t v).rootBest =
      if F.parent v = none then selected G D F w v else none := by
  rw [run_rootBest, notifyInput_rootBest]

/-! ## Old-Tree Broadcast Timing and Exact Delivery Classification -/

private theorem update_report {n : Nat} {W : Type} (edge : Fin n → Fin n → Bool) (D : Nat)
    (v : Fin n) (st : State n W) (inbox : Fin n → Option (Msg n W)) :
    ((protocol edge D).update v st inbox).report =
      if st.clock < D then
        if st.clock + 1 = st.depth then
          match st.parent with
          | none => st.rootBest
          | some p =>
            downcastOr st.report (inbox p)
        else st.report
      else st.report := rfl

theorem report_succ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) :
    (runNotify G D F w (t + 1) v).report =
      if t < D then
        if t + 1 = F.depth v then
          match F.parent v with
          | none => if F.parent v = none then selected G D F w v else none
          | some p =>
            downcastOr (runNotify G D F w t v).report
              (Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) p v)
        else
          (runNotify G D F w t v).report
      else
        (runNotify G D F w t v).report := by
  simp only [Synchronous.run_succ, Synchronous.round, Synchronous.step, update_report]
  rw [runNotify_clock, runNotify_depth, runNotify_parent, runNotify_rootBest]

theorem report_succ_of_ne {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} {v : Fin n}
    (hne : t + 1 ≠ F.depth v) :
    (runNotify G D F w (t + 1) v).report = (runNotify G D F w t v).report := by
  rw [report_succ]
  by_cases hlt : t < D
  · rw [ite_eq_left hlt, ite_eq_right hne]
  · rw [ite_eq_right hlt]

/-- Before its depth boundary, a vertex's latched report is `none`. -/
theorem report_none_before_depth {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} {v : Fin n}
    (ht : t < F.depth v) :
    (runNotify G D F w t v).report = none := by
  induction t with
  | zero =>
    change (if (notifyInput G D F w v).parent = none ∧ (notifyInput G D F w v).depth = 0 then
      (notifyInput G D F w v).rootBest else none) = none
    rw [notifyInput_depth]
    exact ite_eq_right (fun h => Nat.ne_of_gt ht h.2)
  | succ t ih =>
    rw [report_succ_of_ne G D F w (by omega)]
    exact ih (by omega)

theorem report_eq_at_depth {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} {v : Fin n}
    (ht : F.depth v ≤ t) :
    (runNotify G D F w t v).report = (runNotify G D F w (F.depth v) v).report := by
  induction t with
  | zero =>
    have hd : F.depth v = 0 := by omega
    rw [hd]
  | succ t ih =>
    by_cases heq : F.depth v = t + 1
    · rw [heq]
    · rw [report_succ_of_ne G D F w (Ne.symm heq)]
      exact ih (by omega)

/-- During clocks `t < D`, `u` delivers a downcast report to `v` iff `v` is an old
child of `u` and `t = depth u`. -/
theorem delivery_lt_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {t : Nat} (ht : t < D) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v =
      if F.parent v = some u ∧ t = F.depth u then
        some (Msg.downcast (runNotify G D F w t u).report)
      else none := by
  unfold Synchronous.delivery
  dsimp only [protocol]
  rw [runNotify_clock, runNotify_depth, ite_eq_left ht]
  by_cases hcond : F.parent v = some u ∧ t = F.depth u
  · obtain ⟨hpv, htu⟩ := hcond
    have hadj : G.Adj u v := G.adj_symm (hF.parent_adj hpv)
    have hchild : (runNotify G D F w t u).isChild v = true :=
      (runNotify_isChild_iff hF w t u v).mpr hpv
    subst t
    simp [edgeMask, hadj, hpv, hchild]
  · rw [ite_eq_right hcond]
    have hnot : ¬ (t = F.depth u ∧ (runNotify G D F w t u).isChild v = true) := by
      rintro ⟨htu, hchild⟩
      exact hcond ⟨(runNotify_isChild_iff hF w t u v).mp hchild, htu⟩
    rw [ite_eq_right hnot]
    by_cases h : G.Adj u v <;> simp [edgeMask, h]

theorem report_at_depth {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    ∀ d : Nat, ∀ v : Fin n, F.depth v = d →
      (runNotify G D F w d v).report = selected G D F w (F.label v) := by
  intro d
  induction d with
  | zero =>
    intro v hd
    have hpv : F.parent v = none := by
      cases h : F.parent v with
      | none => rfl
      | some p =>
        have hdp := hF.parent_depth h
        omega
    have hlbl : F.label v = v := (hF.root_iff v).mp hpv
    change (if (notifyInput G D F w v).parent = none ∧ (notifyInput G D F w v).depth = 0 then
      (notifyInput G D F w v).rootBest else none) = selected G D F w (F.label v)
    rw [notifyInput_parent, notifyInput_depth, notifyInput_rootBest,
        ite_eq_left ⟨hpv, hd⟩, ite_eq_left hpv, hlbl]
  | succ d ih =>
    intro v hd
    have hdlt : d < D := by
      have hle := hF.depth_le v
      omega
    rw [report_succ, ite_eq_left hdlt, ite_eq_left hd.symm]
    cases hpv : F.parent v with
    | none =>
      have hlbl : F.label v = v := (hF.root_iff v).mp hpv
      dsimp only
      rw [ite_eq_left rfl, hlbl]
    | some p =>
      have hdp : F.depth p = d := by
        have h := hF.parent_depth hpv
        omega
      have hlbl : F.label p = F.label v := hF.parent_label hpv
      dsimp only
      rw [delivery_lt_D hF w hdlt p v, ite_eq_left ⟨hpv, hdp.symm⟩]
      simp only [downcastOr]
      rw [ih p hdp, hlbl]

/-- Once `depth v ≤ t`, vertex `v`'s latched report equals its fragment root's selection. -/
theorem report_eq_selected {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {t : Nat} {v : Fin n} (ht : F.depth v ≤ t) :
    (runNotify G D F w t v).report = selected G D F w (F.label v) := by
  rw [report_eq_at_depth G D F w ht]
  exact report_at_depth hF w (F.depth v) v rfl

/-- Exact timing of the latched report at every clock `t` and vertex `v`. -/
theorem report_timing {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (v : Fin n) :
    (runNotify G D F w t v).report =
      if F.depth v ≤ t then selected G D F w (F.label v) else none := by
  by_cases ht : F.depth v ≤ t
  · rw [ite_eq_left ht]
    exact report_eq_selected hF w ht
  · rw [ite_eq_right ht]
    exact report_none_before_depth G D F w (Nat.lt_of_not_ge ht)

/-- At clock `D`, `u` delivers a crossing candidate to `v` iff `u`'s fragment
selected a candidate with `src = u` and `dst = v`. -/
theorem delivery_eq_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w D) u v =
      match selected G D F w (F.label u) with
      | some c => if c.src = u ∧ c.dst = v then some (Msg.cross c) else none
      | none => none := by
  unfold Synchronous.delivery
  dsimp only [protocol]
  rw [runNotify_clock, ite_eq_right (Nat.lt_irrefl D), ite_eq_left rfl,
      report_eq_selected hF w (hF.depth_le u)]
  cases hc : selected G D F w (F.label u) with
  | none => by_cases h : G.Adj u v <;> simp [edgeMask, h]
  | some c =>
    dsimp only
    by_cases hcond : c.src = u ∧ c.dst = v
    · obtain ⟨hsrc, hdst⟩ := hcond
      have hadj : G.Adj u v := by
        have h := (selected_sound hF w (label_idem hF u) hc).2.2.1
        rwa [hsrc, hdst] at h
      simp [edgeMask, hadj, hsrc, hdst]
    · rw [ite_eq_right hcond]
      by_cases h : G.Adj u v <;> simp [edgeMask, h]

/-- After clock `D`, no messages are delivered. -/
theorem delivery_gt_D {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W)
    {t : Nat} (ht : D < t) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v = none := by
  unfold Synchronous.delivery
  dsimp only [protocol]
  rw [runNotify_clock, ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h : G.Adj u v <;> simp [edgeMask, h]

/-- Complete phase classification of every actual delivery at clock `t` from `u` to `v`:
old-tree broadcast for `t < D`, crossing notification for `t = D`, and `none` otherwise. -/
theorem delivery_classify {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v =
      if t < D then
        if F.parent v = some u ∧ t = F.depth u then
          some (Msg.downcast (selected G D F w (F.label u)))
        else none
      else if t = D then
        match selected G D F w (F.label u) with
        | some c => if c.src = u ∧ c.dst = v then some (Msg.cross c) else none
        | none => none
      else none := by
  by_cases hlt : t < D
  · rw [ite_eq_left hlt, delivery_lt_D hF w hlt u v]
    by_cases hcond : F.parent v = some u ∧ t = F.depth u
    · rw [ite_eq_left hcond, ite_eq_left hcond, report_eq_selected hF w (Nat.le_of_eq hcond.2.symm)]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · rw [ite_eq_right hlt]
    by_cases heq : t = D
    · subst heq
      rw [ite_eq_left rfl]
      exact delivery_eq_D hF w u v
    · rw [ite_eq_right heq]
      exact delivery_gt_D G D F w (by omega) u v

/-- Predicate classification of every non-empty delivery at clock `t` from `u` to `v`. -/
theorem delivery_eq_some_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (u v : Fin n) (m : Msg n W) :
    Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v = some m ↔
      (t < D ∧ F.parent v = some u ∧ t = F.depth u ∧
        m = Msg.downcast (selected G D F w (F.label u))) ∨
      (t = D ∧ ∃ c, selected G D F w (F.label u) = some c ∧
        c.src = u ∧ c.dst = v ∧ m = Msg.cross c) := by
  rw [delivery_classify hF w t u v]
  by_cases hlt : t < D
  · have hne : t ≠ D := by omega
    rw [ite_eq_left hlt]
    by_cases hcond : F.parent v = some u ∧ t = F.depth u
    · rw [ite_eq_left hcond]
      constructor
      · intro h
        exact Or.inl ⟨hlt, hcond.1, hcond.2, (Option.some.inj h).symm⟩
      · rintro (⟨_, _, _, hm⟩ | ⟨heq, _⟩)
        · rw [hm]
        · exact False.elim (hne heq)
    · rw [ite_eq_right hcond]
      constructor
      · intro h; cases h
      · rintro (⟨_, hpv, htu, _⟩ | ⟨heq, _⟩)
        · exact False.elim (hcond ⟨hpv, htu⟩)
        · exact False.elim (hne heq)
  · rw [ite_eq_right hlt]
    by_cases heq : t = D
    · rw [ite_eq_left heq]
      cases hc : selected G D F w (F.label u) with
      | none =>
        constructor
        · intro h; cases h
        · rintro (⟨h1, _⟩ | ⟨_, _, hc', _⟩)
          · exact False.elim (hlt h1)
          · cases hc'
      | some c =>
        dsimp only
        by_cases hep : c.src = u ∧ c.dst = v
        · rw [ite_eq_left hep]
          constructor
          · intro h
            exact Or.inr ⟨heq, c, rfl, hep.1, hep.2, (Option.some.inj h).symm⟩
          · rintro (⟨h1, _⟩ | ⟨_, c', hc', _, _, hm⟩)
            · exact False.elim (hlt h1)
            · rcases Option.some.inj hc' with rfl
              rw [hm]
        · rw [ite_eq_right hep]
          constructor
          · intro h; cases h
          · rintro (⟨h1, _⟩ | ⟨_, c', hc', hsrc, hdst, _⟩)
            · exact False.elim (hlt h1)
            · rcases Option.some.inj hc' with rfl
              exact False.elim (hep ⟨hsrc, hdst⟩)
    · rw [ite_eq_right heq]
      constructor
      · intro h; cases h
      · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact False.elim (hlt h1)
        · exact False.elim (heq h2)

/-! ## Crossing Inbox Storage, Installed Ports, and Local Seed Computation -/

private theorem update_received {n : Nat} {W : Type}
    (edge : Fin n → Fin n → Bool) (D : Nat) (v : Fin n) (st : State n W)
    (inbox : Fin n → Option (Msg n W)) (u : Fin n) :
    ((protocol edge D).update v st inbox).received u =
      if st.clock = D then
        crossCandidate (inbox u)
      else st.received u := by
  by_cases h : st.clock = D <;> simp [protocol, h]

theorem received_succ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v u : Fin n) :
    (runNotify G D F w (t + 1) v).received u =
      if t = D then
        crossCandidate (Synchronous.delivery (protocol (edgeMask G) D) (runNotify G D F w t) u v)
      else
        (runNotify G D F w t v).received u := by
  simp only [Synchronous.run_succ, Synchronous.round, Synchronous.step, update_received]
  rw [runNotify_clock]

/-- Before boundary `D + 1`, no crossing candidates have been recorded. -/
theorem received_none_of_le_D {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} (ht : t ≤ D) (v u : Fin n) :
    (runNotify G D F w t v).received u = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [received_succ, ite_eq_right (by omega)]
    exact ih (by omega)

/-- At boundary `D + 1`, recipient `v`'s stored crossing inbox at sender `u` holds
`u`'s fragment selection iff its endpoints match `(u, v)`, and `none` otherwise. -/
theorem received_at_final {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) :
    (runNotify G D F w (D + 1) v).received u =
      match selected G D F w (F.label u) with
      | some c => if c.src = u ∧ c.dst = v then some c else none
      | none => none := by
  rw [received_succ, ite_eq_left rfl, delivery_eq_D hF w u v]
  cases selected G D F w (F.label u) with
  | none => rfl
  | some c =>
    by_cases h : c.src = u ∧ c.dst = v <;> simp [h]

theorem received_after_final {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} (ht : D + 1 ≤ t)
    (v u : Fin n) :
    (runNotify G D F w t v).received u = (runNotify G D F w (D + 1) v).received u := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : t = D
    · subst heq; rfl
    · rw [received_succ, ite_eq_right heq]
      exact ih (by omega)

theorem received_eq_some_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) (c : Candidate n W) :
    (runNotify G D F w (D + 1) v).received u = some c ↔
      selected G D F w (F.label u) = some c ∧ c.src = u ∧ c.dst = v := by
  rw [received_at_final hF w v u]
  cases hc : selected G D F w (F.label u) with
  | none => simp
  | some c' =>
    dsimp only
    by_cases hep : c'.src = u ∧ c'.dst = v
    · rw [ite_eq_left hep]
      constructor
      · intro h
        rcases Option.some.inj h with rfl
        exact ⟨rfl, hep.1, hep.2⟩
      · rintro ⟨h, _, _⟩
        exact h
    · rw [ite_eq_right hep]
      constructor
      · intro h; cases h
      · rintro ⟨h, hsrc, hdst⟩
        rcases Option.some.inj h with rfl
        exact False.elim (hep ⟨hsrc, hdst⟩)

theorem received_match {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {u v : Fin n} {c : Candidate n W}
    (hc : selected G D F w (F.label u) = some c) (hsrc : c.src = u) (hdst : c.dst = v) :
    (runNotify G D F w (D + 1) v).received u = selected G D F w (F.label u) := by
  rw [hc]
  exact (received_eq_some_iff hF w v u c).mpr ⟨hc, hsrc, hdst⟩

private theorem isSome_eq_true_iff {α : Type} {o : Option α} :
    o.isSome = true ↔ ∃ a, o = some a := by
  cases o <;> simp

/-- The locally installed ports at boundary `D + 1` (old parent, registered old children,
outgoing selected endpoint, incoming selection senders) agree exactly with adjacency in
`joinedGraph (parentGraph hF) G D F w`. -/
theorem localPort_iff_joinedGraph_adj {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) :
    localPort v (runNotify G D F w (D + 1) v) u = true ↔
      (joinedGraph (parentGraph hF) G D F w).Adj v u := by
  unfold localPort
  have hrep : (runNotify G D F w (D + 1) v).report = selected G D F w (F.label v) :=
    report_eq_selected hF w (Nat.le_trans (hF.depth_le v) (Nat.le_succ D))
  simp only [Bool.or_eq_true, decide_eq_true_eq, runNotify_parent,
    runNotify_isChild_iff hF, hrep, isSome_eq_true_iff,
    received_eq_some_iff hF w v u]
  rw [SimpleGraph.sup_adj, parentGraph_adj, selectedGraph_adj hF w]
  constructor
  · rintro (((hpar | hch) | hout) | ⟨c, hc, hsrc, hdst⟩)
    · exact Or.inl (Or.inl hpar)
    · exact Or.inl (Or.inr hch)
    · cases hsel : selected G D F w (F.label v) with
      | none =>
        rw [hsel] at hout
        cases hout
      | some c =>
        rw [hsel] at hout
        obtain ⟨hsrc, hdst⟩ := decide_eq_true_eq.mp hout
        exact Or.inr ⟨F.label v, c, label_idem hF v, hsel, by rw [hsrc, hdst]⟩
    · exact Or.inr ⟨F.label u, c, label_idem hF u, hc, by rw [hsrc, hdst]; exact Sym2.eq_swap⟩
  · rintro ((hpar | hch) | ⟨r, c, hr, hc, hsym⟩)
    · exact Or.inl (Or.inl (Or.inl hpar))
    · exact Or.inl (Or.inl (Or.inr hch))
    · have hsrcLbl : F.label c.src = r := (selected_sound hF w hr hc).1
      rcases Sym2.eq_iff.mp hsym with ⟨hv, hu⟩ | ⟨hv, hu⟩
      · left; right
        have hlbl : F.label v = r := by rw [hv, hsrcLbl]
        rw [hlbl, hc]
        exact decide_eq_true ⟨hv.symm, hu.symm⟩
      · right
        have hlbl : F.label u = r := by rw [hu, hsrcLbl]
        exact ⟨c, by rw [hlbl]; exact hc, hu.symm, hv.symm⟩

theorem localPort_symm {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v u : Fin n) :
    localPort v (runNotify G D F w (D + 1) v) u =
      localPort u (runNotify G D F w (D + 1) u) v := by
  apply Bool.eq_iff_iff.mpr
  rw [localPort_iff_joinedGraph_adj hF w v u, localPort_iff_joinedGraph_adj hF w u v]
  exact ⟨SimpleGraph.adj_symm _, SimpleGraph.adj_symm _⟩

/-- Evaluating `isSeedReport` on each node's locally stored report and crossing inbox
at `c.dst` matches `isSeedBool` exactly. -/
theorem seed_eq_isSeedBool {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) :
    seed G D F w v = isSeedBool G D F w v := by
  unfold seed seedLocal isSeedBool
  rw [report_eq_selected hF w (Nat.le_trans (hF.depth_le v) (Nat.le_succ D))]
  cases hc₁ : selected G D F w (F.label v) with
  | none => rfl
  | some c₁ =>
    dsimp only
    rw [received_at_final hF w v c₁.dst]
    cases hc₂ : selected G D F w (F.label c₁.dst) with
    | none => rfl
    | some c₂ =>
      dsimp only
      by_cases hmatch : c₂.src = c₁.dst ∧ c₂.dst = v
      · rw [ite_eq_left hmatch]
      · rw [ite_eq_right hmatch]
        apply Bool.eq_iff_iff.mpr
        simp only [isSeedReport, Bool.false_eq_true, decide_eq_true_eq, false_iff]
        rintro ⟨_, h1, h2, _⟩
        exact hmatch ⟨h1, h2⟩

theorem seed_eq_true_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) :
    seed G D F w v = true ↔ IsSeed G D F w v := by
  rw [seed_eq_isSeedBool hF w v, isSeedBool_eq_true_iff]

/-- The strictly lower endpoint of a mutually selected edge does not seed the component. -/
theorem seed_false_of_mutual_lt {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {a b : Fin n} (hmut : Mutual G D F w a b) (hlt : a < b) :
    seed G D F w a = false := by
  rw [seed_eq_isSeedBool hF w a]
  rcases hmut with ⟨c₁, c₂, hc₁, hc₂, _, hdst₁, _, _⟩
  unfold isSeedBool
  rw [hc₁]
  dsimp only
  rw [hdst₁, hc₂]
  simp [isSeedReport, hdst₁, not_lt.mpr (le_of_lt hlt)]

/-- The strictly higher endpoint of a mutually selected edge seeds the component. -/
theorem seed_true_of_mutual_lt {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {a b : Fin n} (hmut : Mutual G D F w a b) (hlt : a < b) :
    seed G D F w b = true := by
  rw [seed_eq_true_iff hF w b]
  exact ⟨a, hlt, hmut.symm⟩

/-- Every connected component of `joinedGraph (parentGraph hF) G D F w` has a unique
vertex whose purely local `seed` computation returns `true`. -/
theorem existsUnique_seed_local {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected)
    (hnotSingle : ∃ x y : Fin n, F.label x ≠ F.label y)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    ∃! x : Fin n,
      (joinedGraph (parentGraph hF) G D F w).Reachable v x ∧
      seed G D F w x = true := by
  obtain ⟨x, ⟨hreach, hseed⟩, huniq⟩ :=
    existsUnique_seedBool hF w connected hnotSingle distinct v
  refine ⟨x, ⟨hreach, ?_⟩, ?_⟩
  · rw [seed_eq_isSeedBool hF w x]
    exact hseed
  · intro y ⟨hreachy, hseedy⟩
    rw [seed_eq_isSeedBool hF w y] at hseedy
    exact huniq y ⟨hreachy, hseedy⟩

/-! ## Exact Occupied Slot Accounting -/

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_map_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ => simp

private theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun a => (ys.map (fun b => f a b)).sum)).sum =
    (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (sum_map_zero ys).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

private theorem occupied_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Bool) :
    (xs.map (fun a => Synchronous.occupied ys (fun b => f a b))).sum =
    (ys.map (fun b => Synchronous.occupied xs (fun a => f a b))).sum := by
  have h1 : (xs.map (fun a => Synchronous.occupied ys (fun b => f a b))) =
      xs.map (fun a => (ys.map (fun b => if f a b then 1 else 0)).sum) :=
    congrArg (fun fn => xs.map fn)
      (funext fun a => (sum_map_ite_eq_occupied ys (fun b => f a b)).symm)
  have h2 : (ys.map (fun b => Synchronous.occupied xs (fun a => f a b))) =
      ys.map (fun b => (xs.map (fun a => if f a b then 1 else 0)).sum) :=
    congrArg (fun fn => ys.map fn)
      (funext fun b => (sum_map_ite_eq_occupied xs (fun a => f a b)).symm)
  rw [h1, h2]
  exact sum_map_swap xs ys (fun a b => if f a b then 1 else 0)

/-- Number of old fragment roots that selected an outgoing edge in `SyncMSTMinimum`. -/
def selectedRootCount {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Nat :=
  Synchronous.occupied (List.finRange n)
    (fun r => (F.parent r).isNone && (selected G D F w r).isSome)

/-- Number of vertices serving as the source endpoint of their own fragment's selection. -/
def crossingSourceCount {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Nat :=
  Synchronous.occupied (List.finRange n) (fun u =>
    match selected G D F w (F.label u) with
    | some c => decide (c.src = u)
    | none => false)

theorem roundMessages_lt_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {t : Nat} (ht : t < D) :
    Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w t) =
      Synchronous.occupied (List.finRange n)
        (fun v => (F.parent v).isSome && decide (t + 1 = F.depth v)) := by
  unfold Synchronous.roundMessages
  rw [occupied_flatMap]
  have hmap :
      ((List.finRange n).map (fun u =>
        Synchronous.occupied ((List.finRange n).map (fun v => (u, v)))
          (fun uv => (Synchronous.delivery (protocol (edgeMask G) D)
            (runNotify G D F w t) uv.1 uv.2).isSome))) =
      (List.finRange n).map (fun u =>
        Synchronous.occupied (List.finRange n)
          (fun v => (Synchronous.delivery (protocol (edgeMask G) D)
            (runNotify G D F w t) u v).isSome)) :=
    congrArg (fun fn => (List.finRange n).map fn)
      (funext fun u => occupied_map (List.finRange n) (fun v => (u, v)) _)
  rw [hmap, occupied_swap, ← sum_map_ite_eq_occupied]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext v
  cases hpv : F.parent v with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
    apply occupied_eq_zero
    intro u _
    rw [delivery_lt_D hF w ht u v]
    simp [hpv]
  | some p =>
    have hdp : F.depth p + 1 = F.depth v := hF.parent_depth hpv
    by_cases htv : t + 1 = F.depth v
    · have htime : decide (t + 1 = F.depth v) = true := decide_eq_true htv
      simp only [Option.isSome_some, Bool.true_and, htime, ite_true]
      have hcongr :
          Synchronous.occupied (List.finRange n)
            (fun u => (Synchronous.delivery (protocol (edgeMask G) D)
              (runNotify G D F w t) u v).isSome) =
          Synchronous.occupied (List.finRange n) (fun u => decide (p = u)) := by
        apply occupied_congr
        intro u _
        rw [delivery_lt_D hF w ht u v]
        by_cases hpu : p = u
        · subst hpu
          have htp : t = F.depth p := by omega
          simp [hpv, htp]
        · simp [hpv, hpu]
      rw [hcongr]
      exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange p)
    · simp only [Option.isSome_some, Bool.true_and, htv, decide_false,
        Bool.false_eq_true, ite_false]
      apply occupied_eq_zero
      intro u _
      rw [delivery_lt_D hF w ht u v]
      by_cases hpu : p = u
      · subst hpu
        have htp : t ≠ F.depth p := by omega
        simp [hpv, htp]
      · simp [hpv, hpu]

theorem messages_le_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    ∀ k : Nat, k ≤ D →
      Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) k =
        Synchronous.occupied (List.finRange n)
          (fun v => (F.parent v).isSome && decide (1 ≤ F.depth v ∧ F.depth v ≤ k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    change 0 = _
    symm
    apply occupied_eq_zero
    intro v _
    have h : ¬ (1 ≤ F.depth v ∧ F.depth v ≤ 0) := by omega
    simp only [h, decide_false, Bool.and_false]
  | succ k ih =>
    intro hk
    change Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) k +
        Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w k) = _
    rw [ih (by omega), roundMessages_lt_D hF w (by omega)]
    rw [occupied_add_disjoint]
    · apply occupied_congr
      intro v _
      cases (F.parent v).isSome with
      | false => simp
      | true =>
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        omega
    · intro v _ ⟨h1, h2⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      omega

theorem messages_at_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) D =
      nonrootCount F := by
  rw [messages_le_D hF w D (Nat.le_refl D)]
  unfold nonrootCount
  apply occupied_congr
  intro v _
  cases hpv : F.parent v with
  | none => simp
  | some p =>
    have hdp := hF.parent_depth hpv
    have hle := hF.depth_le v
    have hrange : 1 ≤ F.depth v ∧ F.depth v ≤ D := by omega
    simp [hrange]

theorem roundMessages_eq_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w D) =
      crossingSourceCount G D F w := by
  unfold Synchronous.roundMessages crossingSourceCount
  rw [occupied_flatMap, ← sum_map_ite_eq_occupied]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext u
  rw [occupied_map]
  cases hc : selected G D F w (F.label u) with
  | none =>
    simp only [Bool.false_eq_true, ite_false]
    apply occupied_eq_zero
    intro v _
    rw [delivery_eq_D hF w u v, hc]
    rfl
  | some c =>
    by_cases hsrc : c.src = u
    · have hdec : decide (c.src = u) = true := decide_eq_true hsrc
      simp only [hdec, ite_true]
      have hcongr :
          Synchronous.occupied (List.finRange n)
            (fun v => (Synchronous.delivery (protocol (edgeMask G) D)
              (runNotify G D F w D) u v).isSome) =
          Synchronous.occupied (List.finRange n) (fun v => decide (c.dst = v)) := by
        apply occupied_congr
        intro v _
        rw [delivery_eq_D hF w u v, hc]
        by_cases hdst : c.dst = v <;> simp [hsrc, hdst]
      rw [hcongr]
      exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange c.dst)
    · simp only [hsrc, decide_false, Bool.false_eq_true, ite_false]
      apply occupied_eq_zero
      intro v _
      rw [delivery_eq_D hF w u v, hc]
      simp [hsrc]

theorem crossingSourceCount_eq_selectedRootCount {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    crossingSourceCount G D F w = selectedRootCount G D F w := by
  let pairMatch : Fin n → Fin n → Bool := fun r u =>
    (F.parent r).isNone &&
      match selected G D F w r with
      | some c => decide (c.src = u)
      | none => false
  have hleft :
      ((List.finRange n).map (fun r =>
        Synchronous.occupied (List.finRange n) (fun u => pairMatch r u))).sum =
      selectedRootCount G D F w := by
    unfold selectedRootCount
    rw [← sum_map_ite_eq_occupied]
    apply congrArg List.sum
    apply congrArg (fun fn => (List.finRange n).map fn)
    funext r
    cases hpr : F.parent r with
    | some p =>
      simp only [Option.isNone, Bool.false_and, Bool.false_eq_true, ite_false]
      apply occupied_eq_zero
      intro u _
      simp [pairMatch, hpr]
    | none =>
      cases hc : selected G D F w r with
      | none =>
        simp only [Option.isNone, Option.isSome, Bool.true_and,
          Bool.false_eq_true, ite_false]
        apply occupied_eq_zero
        intro u _
        simp [pairMatch, hpr, hc]
      | some c =>
        simp only [Option.isNone, Option.isSome, Bool.true_and, ite_true]
        have hcongr :
            Synchronous.occupied (List.finRange n) (fun u => pairMatch r u) =
            Synchronous.occupied (List.finRange n) (fun u => decide (c.src = u)) := by
          apply occupied_congr
          intro u _
          simp [pairMatch, hpr, hc]
        rw [hcongr]
        exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange c.src)
  have hright :
      ((List.finRange n).map (fun u =>
        Synchronous.occupied (List.finRange n) (fun r => pairMatch r u))).sum =
      crossingSourceCount G D F w := by
    unfold crossingSourceCount
    rw [← sum_map_ite_eq_occupied]
    apply congrArg List.sum
    apply congrArg (fun fn => (List.finRange n).map fn)
    funext u
    have hpair_iff : ∀ r : Fin n,
        pairMatch r u = true ↔
          r = F.label u ∧
          ∃ c, selected G D F w (F.label u) = some c ∧ c.src = u := by
      intro r
      dsimp only [pairMatch]
      constructor
      · intro h
        obtain ⟨hpr, hsel⟩ := (Bool.and_eq_true _ _).mp h
        have hpr' : F.parent r = none := by
          cases h' : F.parent r with
          | none => rfl
          | some _ =>
            rw [h'] at hpr
            cases hpr
        have hrlbl : F.label r = r := (hF.root_iff r).mp hpr'
        cases hc : selected G D F w r with
        | none =>
          rw [hc] at hsel
          cases hsel
        | some c =>
          rw [hc] at hsel
          have hsrc : c.src = u := decide_eq_true_eq.mp hsel
          have hlbl : F.label u = r := by
            rw [← hsrc]
            exact (selected_sound hF w hrlbl hc).1
          refine ⟨hlbl.symm, c, ?_, hsrc⟩
          rw [hlbl]
          exact hc
      · rintro ⟨rfl, c, hc, hsrc⟩
        have hpr : F.parent (F.label u) = none :=
          (hF.root_iff (F.label u)).mpr (label_idem hF u)
        simp [hpr, hc, hsrc]
    cases hc : selected G D F w (F.label u) with
    | none =>
      simp only [Bool.false_eq_true, ite_false]
      apply occupied_eq_zero
      intro r _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.false_eq_true, iff_false]
      intro h
      rcases (hpair_iff r).mp h with ⟨_, c, hc', _⟩
      rw [hc] at hc'
      cases hc'
    | some c =>
      by_cases hsrc : c.src = u
      · have hdec : decide (c.src = u) = true := decide_eq_true hsrc
        simp only [hdec, ite_true]
        have hcongr :
            Synchronous.occupied (List.finRange n) (fun r => pairMatch r u) =
            Synchronous.occupied (List.finRange n) (fun r => decide (F.label u = r)) := by
          apply occupied_congr
          intro r _
          apply Bool.eq_iff_iff.mpr
          rw [hpair_iff r, decide_eq_true_eq]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, c, hc, hsrc⟩
        rw [hcongr]
        exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange (F.label u))
      · simp only [hsrc, decide_false, Bool.false_eq_true, ite_false]
        apply occupied_eq_zero
        intro r _
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.false_eq_true, iff_false]
        intro h
        rcases (hpair_iff r).mp h with ⟨_, c', hc', hsrc'⟩
        rw [hc] at hc'
        rcases Option.some.inj hc' with rfl
        exact hsrc hsrc'
  rw [← hright, ← occupied_swap, hleft]

theorem roundMessages_gt_D {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} (ht : D < t) :
    Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w t) = 0 := by
  unfold Synchronous.roundMessages
  apply occupied_eq_zero
  intro uv _
  rw [delivery_gt_D G D F w ht uv.1 uv.2]
  rfl

/-- Exact occupied slot count over the `D + 1` rounds of the notify phase:
one downcast message per nonroot plus one crossing notification per selecting root. -/
theorem messages_notify {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) (D + 1) =
      nonrootCount F + selectedRootCount G D F w := by
  change Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) D +
      Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w D) = _
  rw [messages_at_D hF w, roundMessages_eq_D hF w,
      crossingSourceCount_eq_selectedRootCount hF w]

/-- Total occupied slots in the notify phase are bounded by `n`. -/
theorem messages_notify_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) (D + 1) ≤ n := by
  rw [messages_notify hF w]
  unfold nonrootCount selectedRootCount
  rw [occupied_add_disjoint]
  · have h := Synchronous.occupied_le (List.finRange n)
      (fun v => (F.parent v).isSome || ((F.parent v).isNone && (selected G D F w v).isSome))
    simpa using h
  · intro v _ ⟨h1, h2⟩
    cases hp : F.parent v with
    | none =>
      rw [hp] at h1
      cases h1
    | some _ =>
      rw [hp] at h2
      cases h2

theorem messages_after_final {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) {t : Nat} (ht : D + 1 ≤ t) :
    Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) t =
      Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) (D + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases heq : t = D
    · subst heq; rfl
    · change Synchronous.messages (protocol (edgeMask G) D) (notifyInput G D F w) t +
          Synchronous.roundMessages (protocol (edgeMask G) D) (runNotify G D F w t) = _
      rw [roundMessages_gt_D G D F w (by omega), Nat.add_zero]
      exact ih (by omega)

end DistributedAlgorithms.SyncMSTNotify
