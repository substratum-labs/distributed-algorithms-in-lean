import DistributedAlgorithms.SyncMSTIteration

/-!
# Synchronous MST Process-Local Termination

This module adds process-local termination detection and phase-level halting composition
on top of the existing synchronous MST phases (`SyncMSTMinimum`, `SyncMSTNotify`,
`SyncMSTReroot`, and `SyncMSTIteration`).

## Scope and Architecture

- **Process-local stopping on `SyncMSTNotify`**: Each vertex evaluates `localStop` purely
  on its own `SyncMSTNotify.State`, requiring both the clock guard `st.depth ≤ st.clock`
  and `st.report.isNone`. Before a vertex's scheduled downcast reception at clock
  `F.depth v`, a default `none` in `report` is not terminal evidence.
- **Root-to-leaf propagation and boundary agreement**: A root at depth `0` can already
  recognize termination at clock `0`, while each nonroot `v` with parent `p` receives an
  actual `Msg.downcast none` message from `p` at clock `F.depth p` iff `IsTerminal F`.
  Forwarding completes through the existing `SyncMSTNotify` stage so that at the common
  `D + 1` notification boundary all vertices locally agree on whether to halt or continue.
- **Phase composition vs. monolithic round machine**: Rather than building a monolithic
  cross-phase round machine or branching on the global `allLabelsEqual` predicate, each
  phase boundary composes the certified `minimum → notify → (optional reroot)` phases
  using a persistent per-node bit `done : Fin n → Bool`. Vertices with `done v = true`
  retain their existing forest fields and execute no reroot sub-phase; continuing vertices
  adopt `joinedForest`. On reachable coherent configurations, this locally guarded
  composition agrees with `stepForest`/`iterForest`, halts all vertices within at most
  `Nat.log2 n + 1` boundaries, yields a minimum spanning tree, and adds exactly one
  terminal `minimum + notify` phase (`2 * n` rounds and `directedEdgeCount G + 2 * nonrootCount F ≤ directedEdgeCount G + 2 * n`
  occupied message slots, with zero crossing notifications and zero reroot work).
-/

namespace DistributedAlgorithms.SyncMSTTermination

open SyncMSTMinimum
open SyncMSTJoin
open SyncMSTReroot
open SyncMSTIteration

variable {W : Type} [LinearOrder W]

/-! ## Private Structural Helpers -/

private theorem forest_ext {n : Nat} {F₁ F₂ : Forest n}
    (hp : F₁.parent = F₂.parent)
    (hl : F₁.label = F₂.label)
    (hd : F₁.depth = F₂.depth) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hp
  cases hl
  cases hd
  rfl

private theorem parentGraph_congr {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F₁ F₂ : Forest n} (hF₁ : ValidForest G D F₁) (hF₂ : ValidForest G D F₂)
    (heq : F₁ = F₂) : parentGraph hF₁ = parentGraph hF₂ := by
  subst heq
  rfl

private theorem occupied_eq_zero {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ x ∈ xs, f x = false) :
    Synchronous.occupied xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = false := h x (by simp)
    have hxs : Synchronous.occupied xs f = 0 := ih (fun y hy => h y (by simp [hy]))
    simp only [Synchronous.occupied] at hxs ⊢
    simp [hx, hxs]

private theorem list_any_eq_false {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ x ∈ xs, f x = false) : xs.any f = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = false := h x (by simp)
    have hxs : xs.any f = false := ih (fun y hy => h y (by simp [hy]))
    simp [hx, hxs]

private theorem list_any_eq_true {α : Type} {xs : List α} {f : α → Bool}
    {x : α} (hx : x ∈ xs) (hfx : f x = true) : xs.any f = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp [hfx]
    · simp [ih hmem]

private theorem exists_ne_label_of_not_terminal {n : Nat} {F : Forest n}
    (hnot : ¬ IsTerminal F) : ∃ x y : Fin n, F.label x ≠ F.label y := by
  by_contra h
  apply hnot
  intro x y
  by_contra hne
  exact h ⟨x, y, hne⟩

/-! ## Process-Local Termination Predicate on `SyncMSTNotify` -/

/-- Process-local stopping test reading only a vertex's own `SyncMSTNotify.State`.
The clock guard `st.depth ≤ st.clock` is essential: before the scheduled reception
clock `st.depth`, a default `none` in `st.report` is not evidence of termination. -/
def localStop {n : Nat} {W : Type} (st : SyncMSTNotify.State n W) : Bool :=
  decide (st.depth ≤ st.clock) && st.report.isNone

/-- Local stopping bit at clock `t` and vertex `v` in the actual `SyncMSTNotify`
execution. -/
def stopped {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) (v : Fin n) : Bool :=
  localStop (SyncMSTNotify.runNotify G D F w t v)

/-- On a connected graph, a vertex's fragment root selects `none` iff the forest is
already terminal (every vertex carries the same fragment label). -/
theorem selected_label_none_iff_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (v : Fin n) :
    selected G D F w (F.label v) = none ↔ IsTerminal F := by
  have hroot : F.label (F.label v) = F.label v := label_idem hF v
  rw [selected_none_iff_spanning hF w connected hroot]
  constructor
  · intro hall x y
    rw [hall x, hall y]
  · intro hterm x
    exact (hterm x (F.label v)).trans hroot

/-- Exact characterization of the process-local stopping bit at every clock `t` and
vertex `v`: `stopped G D F w t v = true` iff vertex `v` has reached its scheduled
downcast clock `F.depth v ≤ t` and the forest is terminal. -/
theorem stopped_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (t : Nat) (v : Fin n) :
    stopped G D F w t v = true ↔ F.depth v ≤ t ∧ IsTerminal F := by
  unfold stopped localStop
  rw [SyncMSTNotify.runNotify_depth, SyncMSTNotify.runNotify_clock,
      SyncMSTNotify.report_timing hF w t v]
  by_cases ht : F.depth v ≤ t
  · have hdec : decide (F.depth v ≤ t) = true := by simp [ht]
    rw [if_pos ht, hdec, Bool.true_and]
    constructor
    · intro hnone
      have hsel : selected G D F w (F.label v) = none := by
        cases h : selected G D F w (F.label v) with
        | none => rfl
        | some _ =>
          rw [h] at hnone
          cases hnone
      exact ⟨ht, (selected_label_none_iff_terminal hF w connected v).mp hsel⟩
    · rintro ⟨_, hterm⟩
      rw [(selected_label_none_iff_terminal hF w connected v).mpr hterm]
      rfl
  · have hdec : decide (F.depth v ≤ t) = false := by simp [ht]
    rw [hdec, Bool.false_and]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (ht h.1)

/-- Before its scheduled downcast reception (`t < F.depth v`), a vertex holds default
`report = none`, yet the clock guard keeps `stopped` false. -/
theorem stopped_false_before_depth {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {t : Nat} {v : Fin n} (ht : t < F.depth v) :
    (SyncMSTNotify.runNotify G D F w t v).report = none ∧
      stopped G D F w t v = false := by
  have hnot : ¬ F.depth v ≤ t := by omega
  have hdec : decide (F.depth v ≤ t) = false := by simp [hnot]
  constructor
  · rw [SyncMSTNotify.report_timing hF w t v, if_neg hnot]
  · unfold stopped localStop
    rw [SyncMSTNotify.runNotify_depth, SyncMSTNotify.runNotify_clock, hdec, Bool.false_and]

/-- A vertex at depth `0` (such as a fragment root) can recognize termination already at
clock `0`, before deeper vertices receive their downcast. -/
theorem stopped_zero_iff_of_depth_zero {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {r : Fin n} (hr : F.depth r = 0) :
    stopped G D F w 0 r = true ↔ IsTerminal F := by
  rw [stopped_iff hF w connected 0 r, hr]
  exact ⟨fun h => h.2, fun hterm => ⟨Nat.le_refl 0, hterm⟩⟩

/-- Every nonroot `v` with parent `p` receives the downcast message carrying `p`'s
fragment selection from `p` at clock `F.depth p`. -/
theorem parent_delivery_at_depth {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {v p : Fin n} (hp : F.parent v = some p) :
    Synchronous.delivery (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.runNotify G D F w (F.depth p)) p v =
      some (SyncMSTNotify.Msg.downcast (selected G D F w (F.label p))) := by
  have hdp : F.depth p + 1 = F.depth v := hF.parent_depth hp
  have hle : F.depth v ≤ D := hF.depth_le v
  have hlt : F.depth p < D := by omega
  rw [SyncMSTNotify.delivery_classify hF w (F.depth p) p v, if_pos hlt,
      if_pos ⟨hp, rfl⟩]

/-- Every nonroot `v` with parent `p` receives an actual `Msg.downcast none` delivery from
`p` at clock `F.depth p` if and only if the forest is terminal. -/
theorem parent_delivery_downcast_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {v p : Fin n} (hp : F.parent v = some p) :
    Synchronous.delivery (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.runNotify G D F w (F.depth p)) p v =
      some (SyncMSTNotify.Msg.downcast none) ↔ IsTerminal F := by
  rw [parent_delivery_at_depth hF w hp]
  constructor
  · intro h
    injection h with hmsg
    injection hmsg with hsel
    exact (selected_label_none_iff_terminal hF w connected p).mp hsel
  · intro hterm
    rw [(selected_label_none_iff_terminal hF w connected p).mpr hterm]

/-- At any clock `t ≥ D`, every vertex's local stopping bit characterizes `IsTerminal F`. -/
theorem stopped_iff_of_ge_D {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {t : Nat} (ht : D ≤ t) (v : Fin n) :
    stopped G D F w t v = true ↔ IsTerminal F := by
  rw [stopped_iff hF w connected t v]
  have hdv : F.depth v ≤ t := Nat.le_trans (hF.depth_le v) ht
  exact ⟨fun h => h.2, fun hterm => ⟨hdv, hterm⟩⟩

/-- At the common `D + 1` notification boundary, `stopped` holds at `v` iff `IsTerminal F`. -/
theorem stopped_boundary_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (v : Fin n) :
    stopped G D F w (D + 1) v = true ↔ IsTerminal F :=
  stopped_iff_of_ge_D hF w connected (Nat.le_succ D) v

theorem stopped_boundary_eq_false_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (v : Fin n) :
    stopped G D F w (D + 1) v = false ↔ ¬ IsTerminal F := by
  constructor
  · intro hf hterm
    have ht := (stopped_boundary_iff hF w connected v).mpr hterm
    rw [hf] at ht
    cases ht
  · intro hnot
    cases h : stopped G D F w (D + 1) v with
    | false => rfl
    | true => exact False.elim (hnot ((stopped_boundary_iff hF w connected v).mp h))

/-- At the common `D + 1` notification boundary, all vertices locally agree on whether to
halt or continue into reroot. -/
theorem stopped_boundary_agree {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) (u v : Fin n) :
    stopped G D F w (D + 1) u = stopped G D F w (D + 1) v := by
  apply Bool.eq_iff_iff.mpr
  rw [stopped_boundary_iff hF w connected u, stopped_boundary_iff hF w connected v]

/-! ## Exact Terminal-Phase Message Behavior (No Crossing Notifications, No Reroot) -/

/-- At clock `D` of a terminal forest, no vertex delivers a crossing notification. -/
theorem delivery_eq_D_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (hterm : IsTerminal F) (u v : Fin n) :
    Synchronous.delivery (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.runNotify G D F w D) u v = none := by
  simp only [SyncMSTNotify.delivery_eq_D hF w u v,
    terminal_selected_none hF w hterm (label_idem hF u)]

/-- At clock `D` of a terminal forest, zero crossing-notification slots are occupied. -/
theorem roundMessages_eq_D_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (hterm : IsTerminal F) :
    Synchronous.roundMessages (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.runNotify G D F w D) = 0 := by
  unfold Synchronous.roundMessages
  apply occupied_eq_zero
  intro uv _
  rw [delivery_eq_D_of_terminal hF w hterm uv.1 uv.2]
  rfl

/-- On a terminal valid forest, the notification phase sends zero crossing messages and
exactly one downcast message per nonroot (`nonrootCount F`). -/
theorem messages_notify_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (hterm : IsTerminal F) :
    Synchronous.messages (SyncMSTNotify.protocol (edgeMask G) D)
      (SyncMSTNotify.notifyInput G D F w) (D + 1) = nonrootCount F := by
  rw [SyncMSTNotify.messages_notify hF w]
  have hzero : SyncMSTNotify.selectedRootCount G D F w = 0 := by
    unfold SyncMSTNotify.selectedRootCount
    apply occupied_eq_zero
    intro v _
    cases hp : F.parent v with
    | some _ => simp
    | none =>
      have hlbl : F.label v = v := (hF.root_iff v).mp hp
      rw [terminal_selected_none hF w hterm hlbl]
      simp
  rw [hzero, Nat.add_zero]

/-- Round duration of the terminal detection + downcast phase (`minimum` + `notify`,
with no `reroot` sub-phase): `(stageDepth n + 1) + (stageDepth n + 1)`. -/
def terminalPhaseRounds (n : Nat) : Nat :=
  (stageDepth n + 1) + (stageDepth n + 1)

/-- Actual occupied message slots of the terminal detection + downcast phase
(`minimum` + `notify`, with no `reroot` sub-phase). -/
def terminalPhaseMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (F : Forest n) : Nat :=
  minimumStageMessages G w F + notifyStageMessages G w F

theorem terminalPhaseRounds_eq_of_connected {n : Nat} {G : SimpleGraph (Fin n)}
    (connected : G.Connected) :
    terminalPhaseRounds n = 2 * n := by
  obtain ⟨v⟩ := connected.nonempty
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
  unfold terminalPhaseRounds stageDepth
  omega

/-- On a terminal valid forest, the terminal `minimum + notify` phase uses exactly
`directedEdgeCount G + 2 * nonrootCount F` occupied message slots: one label per directed
edge, one upward report per nonroot, one downcast per nonroot, and zero crossing messages. -/
theorem terminalPhaseMessages_eq_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W}
    (hF : ValidForest G (stageDepth n) F)
    (hterm : IsTerminal F) :
    terminalPhaseMessages G w F = directedEdgeCount G + 2 * nonrootCount F := by
  unfold terminalPhaseMessages minimumStageMessages notifyStageMessages
  rw [messages_phase hF w, messages_notify_of_terminal hF w hterm]
  omega

/-- On any valid forest, the `minimum + notify` sub-phases use at most
`directedEdgeCount G + 2 * n` occupied message slots. -/
theorem terminalPhaseMessages_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W}
    (hF : ValidForest G (stageDepth n) F) :
    terminalPhaseMessages G w F ≤ directedEdgeCount G + 2 * n := by
  unfold terminalPhaseMessages minimumStageMessages notifyStageMessages
  rw [messages_phase hF w]
  have hnr : nonrootCount F ≤ n := nonrootCount_le F
  have hnot :
      Synchronous.messages (SyncMSTNotify.protocol (edgeMask G) (stageDepth n))
        (SyncMSTNotify.notifyInput G (stageDepth n) F w) (stageDepth n + 1) ≤ n :=
    SyncMSTNotify.messages_notify_le hF w
  omega

/-! ## Locally Guarded Phase Composition (No Global `allLabelsEqual` Guard) -/

/-- Phase-boundary configuration pairing the forest fields with each vertex's persistent
local halting bit `done v`. -/
structure LocalConfig (n : Nat) where
  forest : Forest n
  done : Fin n → Bool

private theorem localConfig_ext {n : Nat} {c₁ c₂ : LocalConfig n}
    (hf : c₁.forest = c₂.forest) (hd : c₁.done = c₂.done) : c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hf
  cases hd
  rfl

/-- Initial local configuration: `singletonForest n` with every vertex active (`done = false`). -/
def initConfig (n : Nat) : LocalConfig n where
  forest := singletonForest n
  done := fun _ => false

/-- Per-node local halting bit at the `stageDepth n + 1` notification boundary:
either already `done`, or locally stopped in the actual `SyncMSTNotify` execution. -/
def nextDone {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : LocalConfig n) (v : Fin n) : Bool :=
  cfg.done v || stopped G (stageDepth n) cfg.forest w (stageDepth n + 1) v

/-- Pointwise locally guarded phase transition (no `allLabelsEqual` or global guard):
each vertex computes `nextDone G w cfg v` from its own state; halted vertices keep their
prior forest fields (skipping reroot locally), while continuing vertices take their
fields from `joinedForest G (stageDepth n) cfg.forest w`. -/
def stepLocal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : LocalConfig n) : LocalConfig n :=
  let d := nextDone G w cfg
  let nextF := joinedForest G (stageDepth n) cfg.forest w
  { forest :=
      { parent := fun v => if d v then cfg.forest.parent v else nextF.parent v
        label  := fun v => if d v then cfg.forest.label v  else nextF.label v
        depth  := fun v => if d v then cfg.forest.depth v  else nextF.depth v }
    done := d }

/-- Execute `k` locally guarded phase boundaries starting from `initConfig n`. -/
def iterLocal {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → LocalConfig n
  | 0 => initConfig n
  | k + 1 => stepLocal G w (iterLocal G w k)

@[simp] theorem stepLocal_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : LocalConfig n) :
    (stepLocal G w cfg).done = nextDone G w cfg := rfl

theorem stepLocal_forest_eq_of_nextDone_true {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {cfg : LocalConfig n}
    (hd : ∀ v, nextDone G w cfg v = true) :
    (stepLocal G w cfg).forest = cfg.forest := by
  apply forest_ext <;> (funext v; simp [stepLocal, hd v])

theorem stepLocal_forest_eq_of_nextDone_false {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {cfg : LocalConfig n}
    (hd : ∀ v, nextDone G w cfg v = false) :
    (stepLocal G w cfg).forest = joinedForest G (stageDepth n) cfg.forest w := by
  apply forest_ext <;> (funext v; simp [stepLocal, hd v])

/-- Once every vertex has `done v = true`, `stepLocal` is absorbing. -/
theorem stepLocal_eq_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {cfg : LocalConfig n} (hd : ∀ v, cfg.done v = true) :
    stepLocal G w cfg = cfg := by
  have hnext : ∀ v, nextDone G w cfg v = true := by
    intro v
    unfold nextDone
    rw [hd v, Bool.true_or]
  apply localConfig_ext
  · exact stepLocal_forest_eq_of_nextDone_true G w hnext
  · funext v
    rw [stepLocal_done, hnext v, hd v]

/-- Reachable coherence invariant for phase-boundary configurations: either all vertices
are still active (`done = false`), or all vertices have locally halted (`done = true`)
on a terminal forest. -/
def Coherent {n : Nat} (cfg : LocalConfig n) : Prop :=
  (∀ v, cfg.done v = false) ∨ ((∀ v, cfg.done v = true) ∧ IsTerminal cfg.forest)

/-- On any coherent valid configuration over a connected graph, one locally guarded step
agrees with `stepForest`, sets every vertex's `done` bit iff `IsTerminal cfg.forest`,
and preserves `Coherent`. -/
theorem stepLocal_spec {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {cfg : LocalConfig n}
    (hF : ValidForest G (stageDepth n) cfg.forest)
    (connected : G.Connected)
    (hcoh : Coherent cfg) :
    (stepLocal G w cfg).forest = stepForest G w cfg.forest ∧
      (∀ v, (stepLocal G w cfg).done v = true ↔ IsTerminal cfg.forest) ∧
      Coherent (stepLocal G w cfg) := by
  rcases hcoh with hfalse | ⟨htrue, hterm⟩
  · by_cases hterm : IsTerminal cfg.forest
    · have hnext : ∀ v, nextDone G w cfg v = true := by
        intro v
        unfold nextDone
        rw [hfalse v, Bool.false_or]
        exact (stopped_boundary_iff hF w connected v).mpr hterm
      have hfor : (stepLocal G w cfg).forest = cfg.forest :=
        stepLocal_forest_eq_of_nextDone_true G w hnext
      refine ⟨?_, ?_, ?_⟩
      · rw [hfor, stepForest_of_terminal G w hterm]
      · intro v
        rw [stepLocal_done, hnext v]
        exact ⟨fun _ => hterm, fun _ => rfl⟩
      · refine Or.inr ⟨fun v => by rw [stepLocal_done, hnext v], ?_⟩
        rw [hfor]
        exact hterm
    · have hnext : ∀ v, nextDone G w cfg v = false := by
        intro v
        unfold nextDone
        rw [hfalse v, Bool.false_or]
        exact (stopped_boundary_eq_false_iff hF w connected v).mpr hterm
      have hfor : (stepLocal G w cfg).forest = joinedForest G (stageDepth n) cfg.forest w :=
        stepLocal_forest_eq_of_nextDone_false G w hnext
      have hnot : ∃ x y : Fin n, cfg.forest.label x ≠ cfg.forest.label y :=
        exists_ne_label_of_not_terminal hterm
      refine ⟨?_, ?_, ?_⟩
      · rw [hfor, stepForest_of_not_terminal G w hnot]
      · intro v
        rw [stepLocal_done, hnext v]
        constructor
        · intro h
          cases h
        · intro h
          exact False.elim (hterm h)
      · exact Or.inl (fun v => by rw [stepLocal_done, hnext v])
  · have hstep : stepLocal G w cfg = cfg := stepLocal_eq_of_all_done G w htrue
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep, stepForest_of_terminal G w hterm]
    · intro v
      rw [hstep, htrue v]
      exact ⟨fun _ => hterm, fun _ => rfl⟩
    · rw [hstep]
      exact Or.inr ⟨htrue, hterm⟩

/-- Inductive invariant for `iterLocal`: at every phase boundary `k`, the forest agrees
with `iterForest G w k` and the local configuration is coherent. -/
theorem iterLocal_forest_and_coherent [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    (iterLocal G w k).forest = iterForest G w k ∧ Coherent (iterLocal G w k) := by
  induction k with
  | zero =>
    exact ⟨rfl, Or.inl (fun _ => rfl)⟩
  | succ k ih =>
    obtain ⟨hforest, hcoh⟩ := ih
    have hValid : ValidForest G (stageDepth n) (iterLocal G w k).forest := by
      rw [hforest]
      exact iterForest_valid connected distinct k
    have hstep := stepLocal_spec (w := w) hValid connected hcoh
    refine ⟨?_, hstep.2.2⟩
    change (stepLocal G w (iterLocal G w k)).forest = stepForest G w (iterForest G w k)
    rw [hstep.1, hforest]

theorem iterLocal_forest_eq [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    (iterLocal G w k).forest = iterForest G w k :=
  (iterLocal_forest_and_coherent connected distinct k).1

theorem iterLocal_coherent [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    Coherent (iterLocal G w k) :=
  (iterLocal_forest_and_coherent connected distinct k).2

theorem iterLocal_valid [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    ValidForest G (stageDepth n) (iterLocal G w k).forest := by
  rw [iterLocal_forest_eq connected distinct k]
  exact iterForest_valid connected distinct k

/-- At boundary `k + 1`, every vertex's local halting bit is `true` iff the prior forest
`iterForest G w k` was already terminal. -/
theorem iterLocal_done_succ_iff [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) (v : Fin n) :
    (iterLocal G w (k + 1)).done v = true ↔ IsTerminal (iterForest G w k) := by
  have hforest := iterLocal_forest_eq connected distinct k
  have hcoh := iterLocal_coherent connected distinct k
  have hValid := iterLocal_valid connected distinct k
  have hiff := (stepLocal_spec (w := w) hValid connected hcoh).2.1 v
  rw [hforest] at hiff
  exact hiff

/-- At every phase boundary `k`, all vertices agree on their local halting bit. -/
theorem iterLocal_done_agree [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) (u v : Fin n) :
    (iterLocal G w k).done u = (iterLocal G w k).done v := by
  rcases iterLocal_coherent connected distinct k with hfalse | ⟨htrue, _⟩
  · rw [hfalse u, hfalse v]
  · rw [htrue u, htrue v]

theorem iterLocal_add_eq_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat}
    (hd : ∀ v, (iterLocal G w k).done v = true) (d : Nat) :
    iterLocal G w (k + d) = iterLocal G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change stepLocal G w (iterLocal G w (k + d)) = iterLocal G w k
    rw [ih]
    exact stepLocal_eq_of_all_done G w hd

theorem iterLocal_eq_of_all_done_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hd : ∀ v, (iterLocal G w k).done v = true) :
    iterLocal G w m = iterLocal G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact iterLocal_add_eq_of_all_done G w hd (m - k)

/-- Every vertex has locally halted by boundary `Nat.log2 n + 1`. -/
theorem iterLocal_done_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    (iterLocal G w (Nat.log2 n + 1)).done v = true :=
  (iterLocal_done_succ_iff connected distinct (Nat.log2 n) v).mpr
    (iterForest_terminal_log2 connected distinct)

/-! ## Locally Guarded Round and Occupied-Slot Accounting -/

/-- Rounds charged to one locally guarded phase step (using only the local bits `cfg.done`
and `nextDone G w cfg`, with no `allLabelsEqual` guard):
- `0` once all vertices are already `done`;
- `terminalPhaseRounds n` (`minimum` + `notify`, skipping `reroot`) when active vertices
  all locally halt at the notification boundary;
- `activeStageRounds n` (`minimum` + `notify` + `reroot`) when any vertex continues. -/
def localStepRounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : LocalConfig n) : Nat :=
  if (List.finRange n).any (fun v => !cfg.done v) then
    if (List.finRange n).any (fun v => !nextDone G w cfg v) then
      activeStageRounds n
    else
      terminalPhaseRounds n
  else
    0

/-- Occupied message slots charged to one locally guarded phase step (using only the local
bits `cfg.done` and `nextDone G w cfg`, with no `allLabelsEqual` guard):
- `0` once all vertices are already `done`;
- `terminalPhaseMessages G w cfg.forest` (`minimum` + `notify`, skipping `reroot`) when
  active vertices all locally halt at the notification boundary;
- `activeStageMessages G w cfg.forest` (`minimum` + `notify` + `reroot`) when any vertex
  continues. -/
def localStepMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : LocalConfig n) : Nat :=
  if (List.finRange n).any (fun v => !cfg.done v) then
    if (List.finRange n).any (fun v => !nextDone G w cfg v) then
      activeStageMessages G w cfg.forest
    else
      terminalPhaseMessages G w cfg.forest
  else
    0

/-- Cumulative rounds charged over `k` locally guarded phase boundaries. -/
def localIterRounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → Nat
  | 0 => 0
  | k + 1 => localIterRounds G w k + localStepRounds G w (iterLocal G w k)

/-- Cumulative actual occupied message slots charged over `k` locally guarded phase
boundaries. -/
def localIterMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → Nat
  | 0 => 0
  | k + 1 => localIterMessages G w k + localStepMessages G w (iterLocal G w k)

theorem localStepRounds_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {cfg : LocalConfig n} (hd : ∀ v, cfg.done v = true) :
    localStepRounds G w cfg = 0 := by
  have hnone : (List.finRange n).any (fun v => !cfg.done v) = false := by
    apply list_any_eq_false
    intro v _
    simp [hd v]
  unfold localStepRounds
  simp [hnone]

theorem localStepMessages_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {cfg : LocalConfig n} (hd : ∀ v, cfg.done v = true) :
    localStepMessages G w cfg = 0 := by
  have hnone : (List.finRange n).any (fun v => !cfg.done v) = false := by
    apply list_any_eq_false
    intro v _
    simp [hd v]
  unfold localStepMessages
  simp [hnone]

theorem localStepRounds_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {cfg : LocalConfig n}
    (hF : ValidForest G (stageDepth n) cfg.forest)
    (connected : G.Connected)
    (hd : ∀ v, cfg.done v = false)
    (hterm : IsTerminal cfg.forest) :
    localStepRounds G w cfg = terminalPhaseRounds n := by
  obtain ⟨v₀⟩ := connected.nonempty
  have hact : (List.finRange n).any (fun v => !cfg.done v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hd v₀])
  have hstop : (List.finRange n).any (fun v => !nextDone G w cfg v) = false := by
    apply list_any_eq_false
    intro v _
    have hnv : nextDone G w cfg v = true := by
      unfold nextDone
      rw [hd v, Bool.false_or]
      exact (stopped_boundary_iff hF w connected v).mpr hterm
    simp [hnv]
  unfold localStepRounds
  simp [hact, hstop]

theorem localStepMessages_of_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {cfg : LocalConfig n}
    (hF : ValidForest G (stageDepth n) cfg.forest)
    (connected : G.Connected)
    (hd : ∀ v, cfg.done v = false)
    (hterm : IsTerminal cfg.forest) :
    localStepMessages G w cfg = terminalPhaseMessages G w cfg.forest := by
  obtain ⟨v₀⟩ := connected.nonempty
  have hact : (List.finRange n).any (fun v => !cfg.done v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hd v₀])
  have hstop : (List.finRange n).any (fun v => !nextDone G w cfg v) = false := by
    apply list_any_eq_false
    intro v _
    have hnv : nextDone G w cfg v = true := by
      unfold nextDone
      rw [hd v, Bool.false_or]
      exact (stopped_boundary_iff hF w connected v).mpr hterm
    simp [hnv]
  unfold localStepMessages
  simp [hact, hstop]

theorem localStepRounds_of_not_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {cfg : LocalConfig n}
    (hF : ValidForest G (stageDepth n) cfg.forest)
    (connected : G.Connected)
    (hd : ∀ v, cfg.done v = false)
    (hnot : ¬ IsTerminal cfg.forest) :
    localStepRounds G w cfg = activeStageRounds n := by
  obtain ⟨v₀⟩ := connected.nonempty
  have hact : (List.finRange n).any (fun v => !cfg.done v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hd v₀])
  have hnv : nextDone G w cfg v₀ = false := by
    unfold nextDone
    rw [hd v₀, Bool.false_or]
    exact (stopped_boundary_eq_false_iff hF w connected v₀).mpr hnot
  have hcont : (List.finRange n).any (fun v => !nextDone G w cfg v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hnv])
  unfold localStepRounds
  simp [hact, hcont]

theorem localStepMessages_of_not_terminal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W} {cfg : LocalConfig n}
    (hF : ValidForest G (stageDepth n) cfg.forest)
    (connected : G.Connected)
    (hd : ∀ v, cfg.done v = false)
    (hnot : ¬ IsTerminal cfg.forest) :
    localStepMessages G w cfg = activeStageMessages G w cfg.forest := by
  obtain ⟨v₀⟩ := connected.nonempty
  have hact : (List.finRange n).any (fun v => !cfg.done v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hd v₀])
  have hnv : nextDone G w cfg v₀ = false := by
    unfold nextDone
    rw [hd v₀, Bool.false_or]
    exact (stopped_boundary_eq_false_iff hF w connected v₀).mpr hnot
  have hcont : (List.finRange n).any (fun v => !nextDone G w cfg v) = true :=
    list_any_eq_true (List.mem_finRange v₀) (by simp [hnv])
  unfold localStepMessages
  simp [hact, hcont]

theorem localIterRounds_add_eq_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat}
    (hd : ∀ v, (iterLocal G w k).done v = true) (d : Nat) :
    localIterRounds G w (k + d) = localIterRounds G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change localIterRounds G w (k + d) + localStepRounds G w (iterLocal G w (k + d)) =
      localIterRounds G w k
    rw [ih, iterLocal_add_eq_of_all_done G w hd d, localStepRounds_of_all_done G w hd,
        Nat.add_zero]

theorem localIterRounds_eq_of_all_done_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hd : ∀ v, (iterLocal G w k).done v = true) :
    localIterRounds G w m = localIterRounds G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact localIterRounds_add_eq_of_all_done G w hd (m - k)

theorem localIterMessages_add_eq_of_all_done {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k : Nat}
    (hd : ∀ v, (iterLocal G w k).done v = true) (d : Nat) :
    localIterMessages G w (k + d) = localIterMessages G w k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change localIterMessages G w (k + d) + localStepMessages G w (iterLocal G w (k + d)) =
      localIterMessages G w k
    rw [ih, iterLocal_add_eq_of_all_done G w hd d, localStepMessages_of_all_done G w hd,
        Nat.add_zero]

theorem localIterMessages_eq_of_all_done_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {k m : Nat} (hkm : k ≤ m)
    (hd : ∀ v, (iterLocal G w k).done v = true) :
    localIterMessages G w m = localIterMessages G w k := by
  rw [← Nat.add_sub_of_le hkm]
  exact localIterMessages_add_eq_of_all_done G w hd (m - k)

/-- Exact cumulative accounting invariant comparing the locally guarded phase composition
against `SyncMSTIteration`:
- while all vertices are active (`done = false`), cumulative rounds and occupied message
  slots match `iterRounds` and `iterMessages` identically;
- once all vertices have locally halted (`done = true`), cumulative rounds and occupied
  message slots equal `iterRounds` and `iterMessages` plus exactly one terminal
  `minimum + notify` phase (and zero reroot work). -/
theorem localIter_accounting [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) :
    ((∀ v, (iterLocal G w k).done v = false) ∧
        localIterRounds G w k = iterRounds G w k ∧
        localIterMessages G w k = iterMessages G w k) ∨
      ((∀ v, (iterLocal G w k).done v = true) ∧
        IsTerminal (iterForest G w k) ∧
        localIterRounds G w k = iterRounds G w k + terminalPhaseRounds n ∧
        localIterMessages G w k =
          iterMessages G w k + terminalPhaseMessages G w (iterForest G w k)) := by
  induction k with
  | zero =>
    exact Or.inl ⟨fun _ => rfl, rfl, rfl⟩
  | succ k ih =>
    have hforest : (iterLocal G w k).forest = iterForest G w k :=
      iterLocal_forest_eq connected distinct k
    have hValid : ValidForest G (stageDepth n) (iterLocal G w k).forest :=
      iterLocal_valid connected distinct k
    rcases ih with ⟨hfalse, hr, hm⟩ | ⟨htrue, hterm, hr, hm⟩
    · by_cases hterm : IsTerminal (iterForest G w k)
      · have hterm' : IsTerminal (iterLocal G w k).forest := by rwa [hforest]
        have hdone : ∀ v, (iterLocal G w (k + 1)).done v = true :=
          fun v => (iterLocal_done_succ_iff connected distinct k v).mpr hterm
        have hfsucc : iterForest G w (k + 1) = iterForest G w k :=
          stepForest_of_terminal G w hterm
        have htermSucc : IsTerminal (iterForest G w (k + 1)) := by rwa [hfsucc]
        have hlr : localStepRounds G w (iterLocal G w k) = terminalPhaseRounds n :=
          localStepRounds_of_terminal hValid connected hfalse hterm'
        have hlm : localStepMessages G w (iterLocal G w k) =
            terminalPhaseMessages G w (iterForest G w k) := by
          rw [localStepMessages_of_terminal hValid connected hfalse hterm', hforest]
        have hsr : stepRounds (iterForest G w k) = 0 := stepRounds_of_terminal hterm
        have hsm : stepMessages G w (iterForest G w k) = 0 := stepMessages_of_terminal G w hterm
        refine Or.inr ⟨hdone, htermSucc, ?_, ?_⟩
        · change localIterRounds G w k + localStepRounds G w (iterLocal G w k) =
            iterRounds G w k + stepRounds (iterForest G w k) + terminalPhaseRounds n
          rw [hr, hlr, hsr, Nat.add_zero]
        · change localIterMessages G w k + localStepMessages G w (iterLocal G w k) =
            iterMessages G w k + stepMessages G w (iterForest G w k) +
              terminalPhaseMessages G w (iterForest G w (k + 1))
          rw [hm, hlm, hsm, hfsucc, Nat.add_zero]
      · have hterm' : ¬ IsTerminal (iterLocal G w k).forest := by rwa [hforest]
        have hnot : ∃ x y : Fin n, (iterForest G w k).label x ≠ (iterForest G w k).label y :=
          exists_ne_label_of_not_terminal hterm
        have hdone : ∀ v, (iterLocal G w (k + 1)).done v = false := by
          intro v
          cases h : (iterLocal G w (k + 1)).done v with
          | false => rfl
          | true =>
            exact False.elim (hterm ((iterLocal_done_succ_iff connected distinct k v).mp h))
        have hlr : localStepRounds G w (iterLocal G w k) = activeStageRounds n :=
          localStepRounds_of_not_terminal hValid connected hfalse hterm'
        have hlm : localStepMessages G w (iterLocal G w k) =
            activeStageMessages G w (iterForest G w k) := by
          rw [localStepMessages_of_not_terminal hValid connected hfalse hterm', hforest]
        have hsr : stepRounds (iterForest G w k) = activeStageRounds n :=
          stepRounds_of_not_terminal hnot
        have hsm : stepMessages G w (iterForest G w k) =
            activeStageMessages G w (iterForest G w k) :=
          stepMessages_of_not_terminal G w hnot
        refine Or.inl ⟨hdone, ?_, ?_⟩
        · change localIterRounds G w k + localStepRounds G w (iterLocal G w k) =
            iterRounds G w k + stepRounds (iterForest G w k)
          rw [hr, hlr, hsr]
        · change localIterMessages G w k + localStepMessages G w (iterLocal G w k) =
            iterMessages G w k + stepMessages G w (iterForest G w k)
          rw [hm, hlm, hsm]
    · have hstep : iterLocal G w (k + 1) = iterLocal G w k :=
        stepLocal_eq_of_all_done G w htrue
      have hdone : ∀ v, (iterLocal G w (k + 1)).done v = true := by
        intro v
        rw [hstep]
        exact htrue v
      have hfsucc : iterForest G w (k + 1) = iterForest G w k :=
        stepForest_of_terminal G w hterm
      have htermSucc : IsTerminal (iterForest G w (k + 1)) := by rwa [hfsucc]
      have hlr : localStepRounds G w (iterLocal G w k) = 0 :=
        localStepRounds_of_all_done G w htrue
      have hlm : localStepMessages G w (iterLocal G w k) = 0 :=
        localStepMessages_of_all_done G w htrue
      have hsr : stepRounds (iterForest G w k) = 0 := stepRounds_of_terminal hterm
      have hsm : stepMessages G w (iterForest G w k) = 0 := stepMessages_of_terminal G w hterm
      refine Or.inr ⟨hdone, htermSucc, ?_, ?_⟩
      · change localIterRounds G w k + localStepRounds G w (iterLocal G w k) =
          iterRounds G w k + stepRounds (iterForest G w k) + terminalPhaseRounds n
        rw [hr, hlr, hsr, Nat.add_zero, Nat.add_zero]
      · change localIterMessages G w k + localStepMessages G w (iterLocal G w k) =
          iterMessages G w k + stepMessages G w (iterForest G w k) +
            terminalPhaseMessages G w (iterForest G w (k + 1))
        rw [hm, hlm, hsm, hfsucc, Nat.add_zero, Nat.add_zero]

/-- While all prior stages `j < k` were non-terminal, every vertex remains active at
boundary `k` and cumulative local costs match `iterRounds` and `iterMessages`. -/
theorem localIter_before_terminal [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {k : Nat} (hprev : ∀ j < k, ¬ IsTerminal (iterForest G w j)) :
    (∀ v, (iterLocal G w k).done v = false) ∧
      localIterRounds G w k = iterRounds G w k ∧
      localIterMessages G w k = iterMessages G w k := by
  rcases localIter_accounting connected distinct k with hact | ⟨htrue, _, _, _⟩
  · exact hact
  · cases k with
    | zero =>
      obtain ⟨v⟩ := connected.nonempty
      have h := htrue v
      cases h
    | succ k =>
      obtain ⟨v⟩ := connected.nonempty
      have hterm : IsTerminal (iterForest G w k) :=
        (iterLocal_done_succ_iff connected distinct k v).mp (htrue v)
      exact False.elim (hprev k (Nat.lt_succ_self k) hterm)

theorem localIter_accounting_of_done [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {k : Nat} (hd : ∀ v, (iterLocal G w k).done v = true) :
    localIterRounds G w k = iterRounds G w k + terminalPhaseRounds n ∧
      localIterMessages G w k =
        iterMessages G w k + terminalPhaseMessages G w (iterForest G w k) := by
  rcases localIter_accounting connected distinct k with ⟨hfalse, _, _⟩ | ⟨_, _, hr, hm⟩
  · obtain ⟨v⟩ := connected.nonempty
    have h1 := hd v
    rw [hfalse v] at h1
    cases h1
  · exact ⟨hr, hm⟩

/-- Once `iterForest G w k` is terminal (for instance at the first terminal stage `k₀` or
at `Nat.log2 n`), at every boundary `m ≥ k + 1` all vertices are locally halted, the
forest equals `iterForest G w k`, and total rounds/messages equal the active stages up to
`k` plus a single terminal `minimum + notify` phase (at most `2 * n` rounds and
`directedEdgeCount G + 2 * nonrootCount (iterForest G w k) ≤ directedEdgeCount G + 2 * n`
occupied message slots). -/
theorem localIter_of_terminal_ge [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {k m : Nat}
    (hterm : IsTerminal (iterForest G w k))
    (hkm : k + 1 ≤ m) :
    (∀ v, (iterLocal G w m).done v = true) ∧
      (iterLocal G w m).forest = iterForest G w k ∧
      localIterRounds G w m = iterRounds G w k + 2 * n ∧
      localIterMessages G w m =
        iterMessages G w k + (directedEdgeCount G + 2 * nonrootCount (iterForest G w k)) ∧
      localIterRounds G w m ≤ k * (3 * n) + 2 * n ∧
      localIterMessages G w m ≤
        k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n) := by
  have hd1 : ∀ v, (iterLocal G w (k + 1)).done v = true :=
    fun v => (iterLocal_done_succ_iff connected distinct k v).mpr hterm
  have hdm : ∀ v, (iterLocal G w m).done v = true := by
    intro v
    rw [iterLocal_eq_of_all_done_ge G w hkm hd1]
    exact hd1 v
  have hkm' : k ≤ m := Nat.le_trans (Nat.le_succ k) hkm
  have hfor : (iterLocal G w m).forest = iterForest G w k := by
    rw [iterLocal_forest_eq connected distinct m, iterForest_eq_of_terminal_ge G w hkm' hterm]
  obtain ⟨hr, hm⟩ := localIter_accounting_of_done connected distinct hdm
  have hr' : localIterRounds G w m = iterRounds G w k + 2 * n := by
    rw [hr, iterRounds_eq_of_terminal_ge G w hkm' hterm,
        terminalPhaseRounds_eq_of_connected connected]
  have hm' :
      localIterMessages G w m =
        iterMessages G w k + (directedEdgeCount G + 2 * nonrootCount (iterForest G w k)) := by
    rw [hm, iterMessages_eq_of_terminal_ge G w hkm' hterm,
        iterForest_eq_of_terminal_ge G w hkm' hterm,
        terminalPhaseMessages_eq_of_terminal (iterForest_valid connected distinct k) hterm]
  have hIterR : iterRounds G w k ≤ k * (3 * n) := iterRounds_le G w k
  have hIterM : iterMessages G w k ≤ k * (directedEdgeCount G + 3 * n) :=
    iterMessages_le connected distinct k
  have hNR : nonrootCount (iterForest G w k) ≤ n := nonrootCount_le (iterForest G w k)
  refine ⟨hdm, hfor, hr', hm', ?_, ?_⟩
  · omega
  · omega

/-! ## End-to-End Locally Terminating Synchronous MST Theorems -/

/-- Main end-to-end theorem for process-local termination at boundary `Nat.log2 n + 1`:
starting from `initConfig n` without any global `allLabelsEqual` guard in the executable
transitions, within at most `Nat.log2 n + 1` phase boundaries every vertex has locally
halted (`done v = true`), the forest agrees with `iterForest G w (Nat.log2 n)`, its
parent graph is a cut-certified minimum spanning tree of `G`, and total rounds and
actual occupied message slots satisfy:
- `localIterRounds G w (Nat.log2 n + 1) ≤ Nat.log2 n * (3 * n) + 2 * n`,
- `localIterMessages G w (Nat.log2 n + 1) ≤ Nat.log2 n * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n)`. -/
theorem syncMST_local_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n
    let cfg := iterLocal G w (k + 1)
    let hF := iterLocal_valid connected distinct (k + 1)
    (∀ v : Fin n, cfg.done v = true) ∧
      cfg.forest = iterForest G w k ∧
      IsTerminal cfg.forest ∧
      GHS.HasLightestCuts G w (parentGraph hF) ∧
      (parentGraph hF).IsAcyclic ∧
      (parentGraph hF).Connected ∧
      GHS.IsMinimumTree G w (parentGraph hF) ∧
      localIterRounds G w (k + 1) ≤ k * (3 * n) + 2 * n ∧
      localIterMessages G w (k + 1) ≤
        k * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n) := by
  dsimp only
  have hMain := syncMST_log2 connected distinct
  dsimp only at hMain
  rcases hMain with ⟨hTerm, hCuts, hAcyc, hConn, hMST, _, _⟩
  have hStop := localIter_of_terminal_ge connected distinct hTerm (Nat.le_refl (Nat.log2 n + 1))
  rcases hStop with ⟨hDone, hFor, _, _, hRounds, hMsgs⟩
  have hGraph :
      parentGraph (iterLocal_valid connected distinct (Nat.log2 n + 1)) =
        parentGraph (iterForest_valid connected distinct (Nat.log2 n)) :=
    parentGraph_congr _ _ hFor
  refine ⟨hDone, hFor, ?_, ?_, ?_, ?_, ?_, hRounds, hMsgs⟩
  · rwa [hFor]
  · rwa [hGraph]
  · rwa [hGraph]
  · rwa [hGraph]
  · rwa [hGraph]

/-- Running beyond `Nat.log2 n + 1` boundaries leaves the locally halted configuration
frozen and incurs zero additional rounds or occupied message slots. -/
theorem syncMST_local_after_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Sym2 (Fin n) → W}
    (connected : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    {m : Nat} (hm : Nat.log2 n + 1 ≤ m) :
    iterLocal G w m = iterLocal G w (Nat.log2 n + 1) ∧
      (∀ v : Fin n, (iterLocal G w m).done v = true) ∧
      localIterRounds G w m = iterRounds G w (Nat.log2 n) + 2 * n ∧
      localIterMessages G w m =
        iterMessages G w (Nat.log2 n) +
          (directedEdgeCount G + 2 * nonrootCount (iterForest G w (Nat.log2 n))) ∧
      localIterRounds G w m ≤ Nat.log2 n * (3 * n) + 2 * n ∧
      localIterMessages G w m ≤
        Nat.log2 n * (directedEdgeCount G + 3 * n) + (directedEdgeCount G + 2 * n) := by
  have hTerm := iterForest_terminal_log2 connected distinct
  have hd1 : ∀ v, (iterLocal G w (Nat.log2 n + 1)).done v = true :=
    iterLocal_done_log2_succ connected distinct
  have hStop := localIter_of_terminal_ge connected distinct hTerm hm
  rcases hStop with ⟨hDone, _, hReq, hMeq, hRle, hMle⟩
  exact ⟨iterLocal_eq_of_all_done_ge G w hm hd1, hDone, hReq, hMeq, hRle, hMle⟩

end DistributedAlgorithms.SyncMSTTermination
