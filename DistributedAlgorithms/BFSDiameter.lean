import DistributedAlgorithms.BFSParents
import DistributedAlgorithms.BFSAllRoots
import DistributedAlgorithms.TreeConvergecast
import Mathlib.Data.Fintype.Card

namespace DistributedAlgorithms.BFSDiameter

open DistributedAlgorithms.Synchronous

/-!
# Synchronous All-Root BFS Diameter via Two-Stage Max Convergecast

Given a symmetric Boolean adjacency graph on `Fin n` with a designated collector vertex:
1. All-root synchronous BFS (`BFSAllRoots`) discovers each vertex's local distance to every root.
2. In Stage 1, each root's registered BFS tree independently runs a one-shot scalar max
   convergecast (`maxProtocol`) over its locally discovered depths to obtain that root's height.
3. In Stage 2, the collector's registered BFS tree runs another one-shot scalar max convergecast
   whose local inputs are strictly the completed Stage-1 root heights, yielding the exact graph
   diameter as an attained maximum of `BFS.AtDistance` over all ordered vertex pairs.
-/

/-! ## Graph-Theoretic Specifications (Independent of Phase Scheduling) -/

/-- A directed network is connected when every ordered pair has a finite directed walk. -/
def Connected {n : Nat} (edge : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, TreeConvergecast.Reachable edge u v

/-- `h` is the exact height (eccentricity) of `root`: an attained maximum of `BFS.AtDistance`
from `root` over all vertices in `root`'s reachable component. -/
def IsRootHeight {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (h : Nat) : Prop :=
  (∀ v d, BFS.AtDistance edge root v d → d ≤ h) ∧
    ∃ v : Fin n, BFS.AtDistance edge root v h

/-- `diam` is the exact graph diameter: an attained maximum of `BFS.AtDistance`
over all ordered vertex pairs. -/
def IsDiameter {n : Nat} (edge : Fin n → Fin n → Bool) (diam : Nat) : Prop :=
  (∀ u v d, BFS.AtDistance edge u v d → d ≤ diam) ∧
    ∃ u v : Fin n, BFS.AtDistance edge u v diam

theorem isRootHeight_unique {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {h₁ h₂ : Nat} (hh₁ : IsRootHeight edge root h₁) (hh₂ : IsRootHeight edge root h₂) :
    h₁ = h₂ := by
  obtain ⟨v₁, hv₁⟩ := hh₁.2
  obtain ⟨v₂, hv₂⟩ := hh₂.2
  exact Nat.le_antisymm (hh₂.1 v₁ h₁ hv₁) (hh₁.1 v₂ h₂ hv₂)

theorem isDiameter_unique {n : Nat} (edge : Fin n → Fin n → Bool)
    {d₁ d₂ : Nat} (hd₁ : IsDiameter edge d₁) (hd₂ : IsDiameter edge d₂) :
    d₁ = d₂ := by
  obtain ⟨u₁, v₁, huv₁⟩ := hd₁.2
  obtain ⟨u₂, v₂, huv₂⟩ := hd₂.2
  exact Nat.le_antisymm (hd₂.1 u₁ v₁ d₁ huv₁) (hd₁.1 u₂ v₂ d₂ huv₂)

/-! ## Max-Fold Helpers -/

private theorem foldr_cond_max_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (base bound : Nat) (hbase : base ≤ bound)
    (hmem : ∀ x ∈ xs, p x = true → f x ≤ bound) :
    xs.foldr (fun x acc => if p x then max (f x) acc else acc) base ≤ bound := by
  induction xs with
  | nil => exact hbase
  | cons a as ih =>
    simp only [List.foldr_cons]
    have ih' := ih (fun x hx hp => hmem x (List.mem_cons.mpr (Or.inr hx)) hp)
    cases hpa : p a
    · rw [ite_eq_right (fun h => Bool.noConfusion h)]
      exact ih'
    · rw [ite_eq_left rfl]
      exact Nat.max_le.mpr ⟨hmem a (List.mem_cons.mpr (Or.inl rfl)) hpa, ih'⟩

private theorem le_foldr_cond_max_base {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (base : Nat) :
    base ≤ xs.foldr (fun x acc => if p x then max (f x) acc else acc) base := by
  induction xs with
  | nil => exact Nat.le_refl base
  | cons a as ih =>
    simp only [List.foldr_cons]
    cases p a
    · rw [ite_eq_right (fun h => Bool.noConfusion h)]
      exact ih
    · rw [ite_eq_left rfl]
      exact Nat.le_trans ih (Nat.le_max_right _ _)

private theorem le_foldr_cond_max_mem {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (base : Nat) {x : α} (hx : x ∈ xs) (hp : p x = true) :
    f x ≤ xs.foldr (fun y acc => if p y then max (f y) acc else acc) base := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [ite_eq_left hp]
      exact Nat.le_max_left _ _
    · cases p a
      · rw [ite_eq_right (fun h => Bool.noConfusion h)]
        exact ih hmem
      · rw [ite_eq_left rfl]
        exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem foldr_cond_max_attained {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (hne : ∃ x ∈ xs, p x = true) :
    ∃ x ∈ xs, p x = true ∧
      xs.foldr (fun y acc => if p y then max (f y) acc else acc) 0 = f x := by
  induction xs with
  | nil =>
    rcases hne with ⟨_, hx, _⟩
    cases hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    by_cases htail : ∃ x ∈ as, p x = true
    · obtain ⟨x, hx, hpx, heq⟩ := ih htail
      cases hpa : p a
      · refine ⟨x, List.mem_cons.mpr (Or.inr hx), hpx, ?_⟩
        rw [ite_eq_right (fun h => Bool.noConfusion h), heq]
      · rw [ite_eq_left rfl, heq]
        by_cases hle : f a ≤ f x
        · refine ⟨x, List.mem_cons.mpr (Or.inr hx), hpx, ?_⟩
          exact Nat.le_antisymm (Nat.max_le.mpr ⟨hle, Nat.le_refl _⟩) (Nat.le_max_right _ _)
        · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), hpa, ?_⟩
          exact Nat.le_antisymm (Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩) (Nat.le_max_left _ _)
    · have hpa : p a = true := by
        rcases hne with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hpx
        · exact False.elim (htail ⟨x, hmem, hpx⟩)
      have hzero : as.foldr (fun y acc => if p y then max (f y) acc else acc) 0 = 0 := by
        apply Nat.le_zero.mp
        apply foldr_cond_max_le as p f 0 0 (Nat.le_refl 0)
        intro x hx hpx
        exact False.elim (htail ⟨x, hx, hpx⟩)
      refine ⟨a, List.mem_cons.mpr (Or.inl rfl), hpa, ?_⟩
      rw [ite_eq_left hpa, hzero]
      exact Nat.le_antisymm
        (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩) (Nat.le_max_left _ _)

/-- Map a reference contributor set to its maximum over an immutable valuation `val`,
ignoring absent tags. -/
def foldMax {n : Nat} (val : Fin n → Nat) (agg : TreeConvergecast.Contributors n) : Nat :=
  (List.finRange n).foldr (fun x acc => if agg x then max (val x) acc else acc) 0

theorem foldMax_le {n : Nat} (val : Fin n → Nat) (agg : TreeConvergecast.Contributors n)
    (bound : Nat) (h : ∀ x : Fin n, agg x = true → val x ≤ bound) :
    foldMax val agg ≤ bound :=
  foldr_cond_max_le (List.finRange n) agg val 0 bound (Nat.zero_le bound)
    (fun x _ hx => h x hx)

theorem le_foldMax {n : Nat} (val : Fin n → Nat) (agg : TreeConvergecast.Contributors n)
    (x : Fin n) (hx : agg x = true) :
    val x ≤ foldMax val agg :=
  le_foldr_cond_max_mem (List.finRange n) agg val 0 (List.mem_finRange x) hx

theorem foldMax_attained {n : Nat} (val : Fin n → Nat) (agg : TreeConvergecast.Contributors n)
    (hne : ∃ x : Fin n, agg x = true) :
    ∃ x : Fin n, agg x = true ∧ foldMax val agg = val x := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, _, hy, heq⟩ :=
    foldr_cond_max_attained (List.finRange n) agg val ⟨x, List.mem_finRange x, hx⟩
  exact ⟨y, hy, heq⟩

/-! ## Scalar Max Tree Convergecast Protocol -/

/-- Local setup for a scalar max convergecast node: registered tree ports plus local value. -/
structure MaxSetup (n : Nat) where
  marked : Bool
  parent : Option (Fin n)
  children : Fin n → Bool
  own : Nat

/-- Local state for a scalar max convergecast node, mirroring `TreeConvergecast.State`
with constant local `own` value and `Nat` payloads. -/
structure MaxState (n : Nat) where
  marked : Bool
  parent : Option (Fin n)
  children : Fin n → Bool
  own : Nat
  received : Fin n → Option Nat
  result : Option Nat
  sent : Bool

/-- Extend a `TreeConvergecast.Setup` with a local scalar value. -/
def maxSetupOf {n : Nat} (setup : TreeConvergecast.Setup n) (own : Nat) : MaxSetup n where
  marked := setup.marked
  parent := setup.parent
  children := setup.children
  own := own

/-- Whether every registered child port has delivered a scalar report. -/
def maxAllChildrenReceived {n : Nat} (children : Fin n → Bool)
    (received : Fin n → Option Nat) : Bool :=
  (List.finRange n).all (fun c => !children c || (received c).isSome)

/-- Combine a node's constant local value with all latched registered-child maxima. -/
def buildMax {n : Nat} (own : Nat) (children : Fin n → Bool)
    (received : Fin n → Option Nat) : Nat :=
  (List.finRange n).foldr
    (fun c acc =>
      if children c && (received c).isSome then
        max ((received c).getD 0) acc
      else acc)
    own

/-- Latch newly delivered scalar reports from registered children without overwriting prior ones. -/
def maxLatchReceived {n : Nat} (s : MaxState n) (inbox : Fin n → Option Nat) (c : Fin n) :
    Option Nat :=
  match s.received c with
  | some m => some m
  | none => if s.children c then inbox c else none

/-- Freeze any existing scalar result; otherwise compute the local max once all children reported. -/
def maxNextResult {n : Nat} (s : MaxState n) (received' : Fin n → Option Nat) : Option Nat :=
  match s.result with
  | some m => some m
  | none =>
    if s.marked && maxAllChildrenReceived s.children received' then
      some (buildMax s.own s.children received')
    else
      none

/-- Mark the unique upward scalar report as spent once a ready node with a parent executes a round. -/
def maxNextSent {n : Nat} (s : MaxState n) : Bool :=
  s.sent || (s.result.isSome && s.parent.isSome)

/-- Observable readiness predicate on a scalar convergecast state. -/
def maxIsReady {n : Nat} (s : MaxState n) : Bool :=
  s.result.isSome

/-- One-shot synchronous scalar max convergecast over pre-registered parent/child ports. -/
def maxProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (MaxSetup n) (MaxState n) Nat where
  edge := edge
  init := fun _ setup =>
    { marked := setup.marked
      parent := setup.parent
      children := setup.children
      own := setup.own
      received := fun _ => none
      result :=
        if setup.marked && maxAllChildrenReceived setup.children (fun _ => none) then
          some (buildMax setup.own setup.children (fun _ => none))
        else
          none
      sent := false }
  send := fun _ s dst =>
    if !s.sent && (s.parent == some dst) then s.result else none
  update := fun _ s inbox =>
    let rec' := maxLatchReceived s inbox
    { marked := s.marked
      parent := s.parent
      children := s.children
      own := s.own
      received := rec'
      result := maxNextResult s rec'
      sent := maxNextSent s }

/-! ## Compositional Simulation from Reference `TreeConvergecast` -/

/-- Project a reference `TreeConvergecast.State` at vertex `v` to a scalar `MaxState`
by mapping contributor sets through `foldMax val`. -/
def projectState {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) : MaxState n where
  marked := s.marked
  parent := s.parent
  children := s.children
  own := val v
  received := fun c => (s.received c).map (foldMax val)
  result := s.result.map (foldMax val)
  sent := s.sent

/-- Pointwise projection of a reference `TreeConvergecast` configuration. -/
def projectConfig {n : Nat} (val : Fin n → Nat)
    (cfg : Fin n → TreeConvergecast.State n) : Fin n → MaxState n :=
  fun v => projectState val v (cfg v)

theorem projectState_result {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) :
    (projectState val v s).result = s.result.map (foldMax val) := rfl

theorem projectState_received {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) (c : Fin n) :
    (projectState val v s).received c = (s.received c).map (foldMax val) := rfl

theorem projectState_isReady {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) :
    maxIsReady (projectState val v s) = TreeConvergecast.isReady s := by
  unfold maxIsReady TreeConvergecast.isReady
  dsimp only [projectState]
  cases s.result <;> rfl

theorem maxAllChildrenReceived_map {n : Nat} (val : Fin n → Nat)
    (children : Fin n → Bool) (received : Fin n → Option (TreeConvergecast.Contributors n)) :
    maxAllChildrenReceived children (fun c => (received c).map (foldMax val)) =
      TreeConvergecast.allChildrenReceived children received := by
  have hfun :
      (fun c => !children c || ((received c).map (foldMax val)).isSome) =
      (fun c => !children c || (received c).isSome) := by
    funext c
    cases received c <;> rfl
  unfold maxAllChildrenReceived TreeConvergecast.allChildrenReceived
  rw [hfun]

theorem foldMax_buildAggregate {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (children : Fin n → Bool) (received : Fin n → Option (TreeConvergecast.Contributors n)) :
    foldMax val (TreeConvergecast.buildAggregate v children received) =
      buildMax (val v) children (fun c => (received c).map (foldMax val)) := by
  apply Nat.le_antisymm
  · unfold foldMax
    apply foldr_cond_max_le _ _ _ _ _ (Nat.zero_le _)
    intro x _ hagg
    simp only [TreeConvergecast.buildAggregate, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, Bool.and_eq_true] at hagg
    rcases hagg with rfl | ⟨c, hc, hchild, hrec⟩
    · exact le_foldr_cond_max_base _ _ _ _
    · cases hrc : received c with
      | none =>
        rw [hrc] at hrec
        cases hrec
      | some agg =>
        rw [hrc] at hrec
        have h1 : val x ≤ foldMax val agg :=
          le_foldr_cond_max_mem (List.finRange n) agg val 0 (List.mem_finRange x) hrec
        have h2 : foldMax val agg ≤
            buildMax (val v) children (fun y => (received y).map (foldMax val)) := by
          have hp : (children c && ((received c).map (foldMax val)).isSome) = true := by
            rw [hchild, hrc]
            rfl
          have hmem := le_foldr_cond_max_mem (List.finRange n)
            (fun y => children y && ((received y).map (foldMax val)).isSome)
            (fun y => ((received y).map (foldMax val)).getD 0)
            (val v) hc hp
          rw [hrc] at hmem
          exact hmem
        exact Nat.le_trans h1 h2
  · unfold buildMax
    apply foldr_cond_max_le
    · have hv : TreeConvergecast.buildAggregate v children received v = true := by
        simp [TreeConvergecast.buildAggregate]
      exact le_foldr_cond_max_mem (List.finRange n) _ val 0 (List.mem_finRange v) hv
    · intro c hc hp
      simp only [Bool.and_eq_true] at hp
      rcases hp with ⟨hchild, hsome⟩
      cases hrc : received c with
      | none =>
        rw [hrc] at hsome
        cases hsome
      | some agg =>
        change ((received c).map (foldMax val)).getD 0 ≤
          foldMax val (TreeConvergecast.buildAggregate v children received)
        rw [hrc]
        change foldMax val agg ≤ foldMax val (TreeConvergecast.buildAggregate v children received)
        unfold foldMax
        apply foldr_cond_max_le _ _ _ _ _ (Nat.zero_le _)
        intro x hx haggx
        have hmem : TreeConvergecast.buildAggregate v children received x = true := by
          simp only [TreeConvergecast.buildAggregate, Bool.or_eq_true,
            List.any_eq_true, Bool.and_eq_true]
          exact Or.inr ⟨c, hc, hchild, by rw [hrc]; exact haggx⟩
        exact le_foldr_cond_max_mem (List.finRange n) _ val 0 hx hmem

theorem projectState_send {n : Nat} (edge : Fin n → Fin n → Bool) (val : Fin n → Nat)
    (u : Fin n) (s : TreeConvergecast.State n) (dst : Fin n) :
    (maxProtocol edge).send u (projectState val u s) dst =
      ((TreeConvergecast.protocol edge).send u s dst).map (foldMax val) := by
  change (if !s.sent && s.parent == some dst then s.result.map (foldMax val) else none) =
    (if !s.sent && s.parent == some dst then s.result else none).map (foldMax val)
  split <;> rfl

theorem projectConfig_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (val : Fin n → Nat)
    (cfg : Fin n → TreeConvergecast.State n) (u v : Fin n) :
    delivery (maxProtocol edge) (projectConfig val cfg) u v =
      (delivery (TreeConvergecast.protocol edge) cfg u v).map (foldMax val) := by
  unfold delivery
  change (if edge u v then (maxProtocol edge).send u (projectState val u (cfg u)) v else none) =
    (if edge u v then (TreeConvergecast.protocol edge).send u (cfg u) v else none).map (foldMax val)
  by_cases h : edge u v = true
  · rw [ite_eq_left h, ite_eq_left h]
    exact projectState_send edge val u (cfg u) v
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem projectConfig_delivery_isSome {n : Nat} (edge : Fin n → Fin n → Bool)
    (val : Fin n → Nat) (cfg : Fin n → TreeConvergecast.State n) (u v : Fin n) :
    (delivery (maxProtocol edge) (projectConfig val cfg) u v).isSome =
      (delivery (TreeConvergecast.protocol edge) cfg u v).isSome := by
  rw [projectConfig_delivery]
  cases delivery (TreeConvergecast.protocol edge) cfg u v <;> rfl

theorem projectConfig_roundMessages {n : Nat} (edge : Fin n → Fin n → Bool)
    (val : Fin n → Nat) (cfg : Fin n → TreeConvergecast.State n) :
    roundMessages (maxProtocol edge) (projectConfig val cfg) =
      roundMessages (TreeConvergecast.protocol edge) cfg := by
  have hfun :
      (fun uv : Fin n × Fin n =>
        (delivery (maxProtocol edge) (projectConfig val cfg) uv.1 uv.2).isSome) =
      (fun uv : Fin n × Fin n =>
        (delivery (TreeConvergecast.protocol edge) cfg uv.1 uv.2).isSome) := by
    funext uv
    exact projectConfig_delivery_isSome edge val cfg uv.1 uv.2
  unfold roundMessages
  rw [hfun]

theorem projectState_latchReceived {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) (inbox : Fin n → Option (TreeConvergecast.Contributors n)) :
    maxLatchReceived (projectState val v s) (fun c => (inbox c).map (foldMax val)) =
      fun c => (TreeConvergecast.latchReceived s inbox c).map (foldMax val) := by
  funext c
  unfold maxLatchReceived TreeConvergecast.latchReceived
  dsimp only [projectState]
  cases s.received c with
  | some agg => rfl
  | none =>
    simp only [Option.map_none]
    by_cases hc : s.children c = true <;> simp [hc]

theorem projectState_nextResult {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) (rec' : Fin n → Option (TreeConvergecast.Contributors n)) :
    maxNextResult (projectState val v s) (fun c => (rec' c).map (foldMax val)) =
      (TreeConvergecast.nextResult v s rec').map (foldMax val) := by
  unfold maxNextResult TreeConvergecast.nextResult
  dsimp only [projectState]
  cases s.result with
  | some agg => rfl
  | none =>
    simp only [Option.map_none, maxAllChildrenReceived_map]
    split
    · simp only [Option.map_some, foldMax_buildAggregate]
    · rfl

theorem projectState_nextSent {n : Nat} (val : Fin n → Nat) (v : Fin n)
    (s : TreeConvergecast.State n) :
    maxNextSent (projectState val v s) = TreeConvergecast.nextSent s := by
  unfold maxNextSent TreeConvergecast.nextSent
  dsimp only [projectState]
  cases s.result <;> rfl

theorem projectState_init {n : Nat} (edge : Fin n → Fin n → Bool) (val : Fin n → Nat)
    (v : Fin n) (setup : TreeConvergecast.Setup n) :
    (maxProtocol edge).init v (maxSetupOf setup (val v)) =
      projectState val v ((TreeConvergecast.protocol edge).init v setup) := by
  have hrec : (fun (_ : Fin n) => (none : Option Nat)) =
      fun c => ((none : Option (TreeConvergecast.Contributors n))).map (foldMax val) := rfl
  have hall : maxAllChildrenReceived setup.children (fun _ => none) =
      TreeConvergecast.allChildrenReceived setup.children (fun _ => none) := by
    rw [hrec, maxAllChildrenReceived_map]
  have hres :
      (if setup.marked && maxAllChildrenReceived setup.children (fun _ => none) then
        some (buildMax (val v) setup.children (fun _ => none))
      else none) =
      (if setup.marked && TreeConvergecast.allChildrenReceived setup.children (fun _ => none) then
        some (TreeConvergecast.buildAggregate v setup.children (fun _ => none))
      else none).map (foldMax val) := by
    rw [hall]
    by_cases h :
        (setup.marked && TreeConvergecast.allChildrenReceived setup.children (fun _ => none)) = true
    · rw [ite_eq_left h, ite_eq_left h]
      change some (buildMax (val v) setup.children
        (fun c => (none : Option (TreeConvergecast.Contributors n)).map (foldMax val))) =
        some (foldMax val (TreeConvergecast.buildAggregate v setup.children (fun _ => none)))
      rw [foldMax_buildAggregate]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl
  exact congrArg
    (fun r => MaxState.mk setup.marked setup.parent setup.children (val v) (fun _ => none) r false)
    hres

theorem projectConfig_round {n : Nat} (edge : Fin n → Fin n → Bool) (val : Fin n → Nat)
    (cfg : Fin n → TreeConvergecast.State n) :
    round (maxProtocol edge) (projectConfig val cfg) =
      projectConfig val (round (TreeConvergecast.protocol edge) cfg) := by
  funext v
  unfold round step
  rw [show (fun c => delivery (maxProtocol edge) (projectConfig val cfg) c v) =
      (fun c => (delivery (TreeConvergecast.protocol edge) cfg c v).map (foldMax val)) from
    funext (fun c => projectConfig_delivery edge val cfg c v)]
  dsimp only [projectConfig, maxProtocol, TreeConvergecast.protocol]
  rw [projectState_latchReceived, projectState_nextResult, projectState_nextSent]
  rfl

theorem run_maxProtocol_eq_projectConfig {n : Nat} (edge : Fin n → Fin n → Bool)
    (setup : Fin n → TreeConvergecast.Setup n) (val : Fin n → Nat) (t : Nat) :
    run (maxProtocol edge) (fun v => maxSetupOf (setup v) (val v)) t =
      projectConfig val (run (TreeConvergecast.protocol edge) setup t) := by
  induction t with
  | zero =>
    funext v
    exact projectState_init edge val v (setup v)
  | succ t ih =>
    rw [run_succ, run_succ, ih, projectConfig_round]

theorem messages_maxProtocol_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (setup : Fin n → TreeConvergecast.Setup n) (val : Fin n → Nat) (t : Nat) :
    messages (maxProtocol edge) (fun v => maxSetupOf (setup v) (val v)) t =
      messages (TreeConvergecast.protocol edge) setup t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [messages]
    rw [ih, run_maxProtocol_eq_projectConfig, projectConfig_roundMessages]

/-! ## Local All-Root BFS Depth Lemmas -/

/-- Local depth discovered at vertex `v` for tree `root` after `D` rounds of all-root BFS. -/
def depthValue {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D : Nat) (v : Fin n) : Nat :=
  (BFSAllRoots.distanceAt edge D v root).getD 0

theorem distanceAt_eq_some_iff_atDistance {n : Nat} (edge : Fin n → Fin n → Bool)
    (D : Nat) (v root : Fin n) (d : Nat) :
    BFSAllRoots.distanceAt edge D v root = some d ↔ d ≤ D ∧ BFS.AtDistance edge root v d := by
  rw [BFSAllRoots.distanceAt_eq_some_iff]
  rfl

theorem depthValue_atDistance_of_reachable {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (v : Fin n)
    (cover : BFS.CoversReachable edge root D)
    (hreach : TreeConvergecast.Reachable edge root v) :
    BFSAllRoots.distanceAt edge D v root = some (depthValue edge root D v) ∧
      BFS.AtDistance edge root v (depthValue edge root D v) := by
  have hsome := (BFSAllRoots.distanceAt_isSome_at_cover edge D v root cover).mpr hreach
  cases hd : BFSAllRoots.distanceAt edge D v root with
  | none => simp [hd] at hsome
  | some d =>
    have hval : depthValue edge root D v = d := by simp [depthValue, hd]
    rw [hval]
    exact ⟨rfl, ((distanceAt_eq_some_iff_atDistance edge D v root d).mp hd).2⟩

theorem depthValue_eq_of_atDistance {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (v : Fin n) (d : Nat)
    (cover : BFS.CoversReachable edge root D) (hd : BFS.AtDistance edge root v d) :
    depthValue edge root D v = d := by
  have hdist := (depthValue_atDistance_of_reachable edge root D v cover ⟨d, hd.1⟩).2
  exact TreeConvergecast.atDistance_unique hdist hd

/-! ## Stage 1: Per-Root Height Convergecast -/

/-- Local setup for `root`'s first-stage height convergecast after discovery horizon `D`. -/
def heightSetup {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D : Nat) (v : Fin n) :
    MaxSetup n :=
  maxSetupOf (TreeConvergecast.setupInput edge root D v) (depthValue edge root D v)

/-- Configuration of `root`'s first-stage max convergecast after `t` aggregation rounds. -/
abbrev heightConfig {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat) :
    Fin n → MaxState n :=
  run (maxProtocol edge) (heightSetup edge root D) t

/-- Observable root output of `root`'s first-stage height convergecast after `t` rounds. -/
def heightAt {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat) : Option Nat :=
  (heightConfig edge root D t root).result

theorem heightConfig_eq_projectConfig {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D t : Nat) :
    heightConfig edge root D t =
      projectConfig (depthValue edge root D) (TreeConvergecast.config edge root D t) :=
  run_maxProtocol_eq_projectConfig edge (TreeConvergecast.setupInput edge root D)
    (depthValue edge root D) t

theorem heightAt_eq_map {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat) :
    heightAt edge root D t =
      ((TreeConvergecast.config edge root D t root).result).map
        (foldMax (depthValue edge root D)) := by
  unfold heightAt
  rw [heightConfig_eq_projectConfig]
  rfl

theorem heightAt_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (h : Nat)
    (hres : heightAt edge root D t₁ = some h) :
    heightAt edge root D t₂ = some h := by
  rw [heightAt_eq_map] at hres ⊢
  cases hr : (TreeConvergecast.config edge root D t₁ root).result with
  | none =>
    rw [hr] at hres
    cases hres
  | some agg =>
    rw [hr] at hres
    have hr₂ := TreeConvergecast.result_persistent edge
      (TreeConvergecast.setupInput edge root D) root agg hle hr
    rw [hr₂]
    exact hres

theorem heightAt_isSome_of_ge {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (ht : D ≤ t) :
    (heightAt edge root D t).isSome = true := by
  have hready := TreeConvergecast.root_ready_from_D edge root D t symm ht
  rw [heightAt_eq_map]
  cases hr : (TreeConvergecast.config edge root D t root).result with
  | none => simp [TreeConvergecast.isReady, hr] at hready
  | some _ => rfl

theorem heightAt_stable_from_D {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (ht : D ≤ t) :
    heightAt edge root D t = heightAt edge root D D := by
  have hsome := heightAt_isSome_of_ge edge root D D symm (Nat.le_refl D)
  cases hh : heightAt edge root D D with
  | none => simp [hh] at hsome
  | some h => exact heightAt_persistent edge root D ht h hh

/-- Soundness of Stage 1 at any round: whenever `root` produces a height, it is exact. -/
theorem heightAt_sound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (cover : BFS.CoversReachable edge root D)
    (h : Nat) (hres : heightAt edge root D t = some h) :
    IsRootHeight edge root h := by
  rw [heightAt_eq_map] at hres
  cases hagg : (TreeConvergecast.config edge root D t root).result with
  | none =>
    rw [hagg] at hres
    cases hres
  | some agg =>
    rw [hagg] at hres
    change some (foldMax (depthValue edge root D) agg) = some h at hres
    injection hres with hh
    subst hh
    have hiff : ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable edge root x :=
      TreeConvergecast.root_result_iff_reachable edge root D symm cover t agg hagg
    constructor
    · intro v d hd
      have hv_agg : agg v = true := (hiff v).mpr ⟨d, hd.1⟩
      have hval : depthValue edge root D v = d :=
        depthValue_eq_of_atDistance edge root D v d cover hd
      rw [← hval]
      exact le_foldMax (depthValue edge root D) agg v hv_agg
    · have hne : ∃ x : Fin n, agg x = true :=
        ⟨root, (hiff root).mpr ⟨0, Walk.seed root (by simp)⟩⟩
      obtain ⟨v, hv_agg, heq⟩ := foldMax_attained (depthValue edge root D) agg hne
      have hv_reach : TreeConvergecast.Reachable edge root v := (hiff v).mp hv_agg
      have hdist := (depthValue_atDistance_of_reachable edge root D v cover hv_reach).2
      exact ⟨v, heq ▸ hdist⟩

/-- Stage 1 completeness and stability: for every `t ≥ D`, `root` persistently holds its
exact graph height. -/
theorem heightAt_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (cover : BFS.CoversReachable edge root D) (ht : D ≤ t) :
    ∃ h, heightAt edge root D t = some h ∧ IsRootHeight edge root h := by
  obtain ⟨agg, hagg, _⟩ := TreeConvergecast.root_convergecast_complete edge root D t symm cover ht
  have hres : heightAt edge root D t = some (foldMax (depthValue edge root D) agg) := by
    rw [heightAt_eq_map, hagg]
    rfl
  exact ⟨foldMax (depthValue edge root D) agg, hres,
    heightAt_sound edge root D t symm cover _ hres⟩

theorem height_delivery_isSome_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (u v : Fin n) :
    (delivery (maxProtocol edge) (heightConfig edge root D t) u v).isSome =
      (delivery (TreeConvergecast.protocol edge)
        (TreeConvergecast.config edge root D t) u v).isSome := by
  rw [heightConfig_eq_projectConfig]
  exact projectConfig_delivery_isSome edge (depthValue edge root D)
    (TreeConvergecast.config edge root D t) u v

theorem height_send_once {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D : Nat)
    (t₁ t₂ : Nat) (u v₁ v₂ : Fin n) (m₁ m₂ : Nat)
    (h₁ : delivery (maxProtocol edge) (heightConfig edge root D t₁) u v₁ = some m₁)
    (h₂ : delivery (maxProtocol edge) (heightConfig edge root D t₂) u v₂ = some m₂) :
    t₁ = t₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
  rw [heightConfig_eq_projectConfig, projectConfig_delivery] at h₁ h₂
  cases hd₁ : delivery (TreeConvergecast.protocol edge)
      (TreeConvergecast.config edge root D t₁) u v₁ with
  | none => rw [hd₁] at h₁; cases h₁
  | some a₁ =>
    cases hd₂ : delivery (TreeConvergecast.protocol edge)
        (TreeConvergecast.config edge root D t₂) u v₂ with
    | none => rw [hd₂] at h₂; cases h₂
    | some a₂ =>
      rw [hd₁] at h₁
      rw [hd₂] at h₂
      change some (foldMax (depthValue edge root D) a₁) = some m₁ at h₁
      change some (foldMax (depthValue edge root D) a₂) = some m₂ at h₂
      injection h₁ with hm₁
      injection h₂ with hm₂
      obtain ⟨ht, hv, ha⟩ :=
        TreeConvergecast.send_once edge root D t₁ t₂ u v₁ v₂ a₁ a₂ hd₁ hd₂
      refine ⟨ht, hv, ?_⟩
      rw [← hm₁, ← hm₂, ha]

theorem height_messages_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat) :
    messages (maxProtocol edge) (heightSetup edge root D) t =
      messages (TreeConvergecast.protocol edge) (TreeConvergecast.setupInput edge root D) t :=
  messages_maxProtocol_eq edge (TreeConvergecast.setupInput edge root D)
    (depthValue edge root D) t

theorem height_messages_le {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (cover : BFS.CoversReachable edge root D) :
    messages (maxProtocol edge) (heightSetup edge root D) t ≤
      TreeBroadcast.reachableCount edge root - 1 := by
  rw [height_messages_eq]
  exact TreeConvergecast.messages_le_total edge root D t symm cover

/-! ## Stage 2: Collector Diameter Convergecast -/

/-- Local scalar height extracted from vertex `v`'s completed Stage-1 execution. -/
def stage1HeightValue {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) (v : Fin n) : Nat :=
  (heightAt edge v D D).getD 0

/-- Local setup for the collector's second-stage max convergecast.
A vertex activates in Stage 2 only when its own first-stage height convergecast has completed
with `some h`; otherwise it remains inactive (`marked := false`). -/
def diameterSetup {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D : Nat)
    (v : Fin n) : MaxSetup n :=
  let base := TreeConvergecast.setupInput edge collector D v
  match heightAt edge v D D with
  | some h => maxSetupOf base h
  | none => { marked := false, parent := base.parent, children := base.children, own := 0 }

/-- Configuration of the collector's second-stage max convergecast after `t` rounds,
following `D` discovery rounds and `D` first-stage aggregation rounds. -/
abbrev diameterConfig {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D t : Nat) :
    Fin n → MaxState n :=
  run (maxProtocol edge) (diameterSetup edge collector D) t

/-- Observable collector output after `D` discovery/first-stage rounds and `t` second-stage rounds. -/
def diameterAt {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D t : Nat) :
    Option Nat :=
  (diameterConfig edge collector D t collector).result

/-- A vertex without a completed first-stage output cannot activate in the second stage. -/
theorem diameterSetup_inactive_of_stage1_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (collector : Fin n) (D : Nat) (v : Fin n) (hnone : heightAt edge v D D = none) :
    (diameterSetup edge collector D v).marked = false := by
  simp [diameterSetup, hnone]

/-- On any symmetric graph, every vertex completes Stage 1 by round `D` and initiates
Stage 2 strictly from that completed Stage-1 output. -/
theorem stage1_completed_for_stage2 {n : Nat} (edge : Fin n → Fin n → Bool)
    (collector : Fin n) (D : Nat) (symm : ∀ a b, edge a b = edge b a) (v : Fin n) :
    ∃ h, heightAt edge v D D = some h ∧
      diameterSetup edge collector D v =
        maxSetupOf (TreeConvergecast.setupInput edge collector D v) h := by
  have hsome := heightAt_isSome_of_ge edge v D D symm (Nat.le_refl D)
  cases hh : heightAt edge v D D with
  | none => simp [hh] at hsome
  | some h => exact ⟨h, rfl, by simp [diameterSetup, hh]⟩

theorem diameterSetup_eq_maxSetupOf {n : Nat} (edge : Fin n → Fin n → Bool)
    (collector : Fin n) (D : Nat) (symm : ∀ a b, edge a b = edge b a) :
    diameterSetup edge collector D =
      fun v => maxSetupOf (TreeConvergecast.setupInput edge collector D v)
        (stage1HeightValue edge D v) := by
  funext v
  obtain ⟨h, hh, hsetup⟩ := stage1_completed_for_stage2 edge collector D symm v
  simp [hsetup, stage1HeightValue, hh]

theorem diameterConfig_eq_projectConfig {n : Nat} (edge : Fin n → Fin n → Bool)
    (collector : Fin n) (D t : Nat) (symm : ∀ a b, edge a b = edge b a) :
    diameterConfig edge collector D t =
      projectConfig (stage1HeightValue edge D) (TreeConvergecast.config edge collector D t) := by
  unfold diameterConfig
  rw [diameterSetup_eq_maxSetupOf edge collector D symm]
  exact run_maxProtocol_eq_projectConfig edge (TreeConvergecast.setupInput edge collector D)
    (stage1HeightValue edge D) t

theorem diameterAt_eq_map {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) :
    diameterAt edge collector D t =
      ((TreeConvergecast.config edge collector D t collector).result).map
        (foldMax (stage1HeightValue edge D)) := by
  unfold diameterAt
  rw [diameterConfig_eq_projectConfig edge collector D t symm]
  rfl

theorem diameterAt_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D : Nat) (symm : ∀ a b, edge a b = edge b a) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (diam : Nat)
    (hres : diameterAt edge collector D t₁ = some diam) :
    diameterAt edge collector D t₂ = some diam := by
  rw [diameterAt_eq_map edge collector D t₁ symm] at hres
  rw [diameterAt_eq_map edge collector D t₂ symm]
  cases hr : (TreeConvergecast.config edge collector D t₁ collector).result with
  | none =>
    rw [hr] at hres
    cases hres
  | some agg =>
    rw [hr] at hres
    have hr₂ := TreeConvergecast.result_persistent edge
      (TreeConvergecast.setupInput edge collector D) collector agg hle hr
    rw [hr₂]
    exact hres

theorem diameterAt_isSome_of_ge {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (ht : D ≤ t) :
    (diameterAt edge collector D t).isSome = true := by
  have hready := TreeConvergecast.root_ready_from_D edge collector D t symm ht
  rw [diameterAt_eq_map edge collector D t symm]
  cases hr : (TreeConvergecast.config edge collector D t collector).result with
  | none => simp [TreeConvergecast.isReady, hr] at hready
  | some _ => rfl

theorem diameterAt_stable_from_D {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (ht : D ≤ t) :
    diameterAt edge collector D t = diameterAt edge collector D D := by
  have hsome := diameterAt_isSome_of_ge edge collector D D symm (Nat.le_refl D)
  cases hd : diameterAt edge collector D D with
  | none => simp [hd] at hsome
  | some diam => exact diameterAt_persistent edge collector D symm ht diam hd

theorem stage1HeightValue_isRootHeight {n : Nat} (edge : Fin n → Fin n → Bool)
    (D : Nat) (symm : ∀ a b, edge a b = edge b a)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) (u : Fin n) :
    IsRootHeight edge u (stage1HeightValue edge D u) := by
  obtain ⟨h, hh, hroot⟩ := heightAt_complete edge u D D symm (cover u) (Nat.le_refl D)
  simpa [stage1HeightValue, hh] using hroot

/-- Soundness of Stage 2 at any round: whenever the collector produces an output,
it is the exact graph diameter. -/
theorem diameterAt_sound {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D)
    (diam : Nat) (hres : diameterAt edge collector D t = some diam) :
    IsDiameter edge diam := by
  rw [diameterAt_eq_map edge collector D t symm] at hres
  cases hagg : (TreeConvergecast.config edge collector D t collector).result with
  | none =>
    rw [hagg] at hres
    cases hres
  | some agg =>
    rw [hagg] at hres
    change some (foldMax (stage1HeightValue edge D) agg) = some diam at hres
    injection hres with hdiam
    subst hdiam
    have hiff : ∀ x : Fin n, agg x = true ↔ TreeConvergecast.Reachable edge collector x :=
      TreeConvergecast.root_result_iff_reachable edge collector D symm (cover collector) t agg hagg
    have hall : ∀ u : Fin n, agg u = true := fun u => (hiff u).mpr (conn collector u)
    constructor
    · intro u v d hd
      have hroot := stage1HeightValue_isRootHeight edge D symm cover u
      exact Nat.le_trans (hroot.1 v d hd)
        (le_foldMax (stage1HeightValue edge D) agg u (hall u))
    · obtain ⟨u, _, heq⟩ :=
        foldMax_attained (stage1HeightValue edge D) agg ⟨collector, hall collector⟩
      obtain ⟨v, hv⟩ := (stage1HeightValue_isRootHeight edge D symm cover u).2
      exact ⟨u, v, heq ▸ hv⟩

/-- Stage 2 completeness: for every `t ≥ D`, the collector persistently outputs
the exact graph diameter. -/
theorem diameterAt_complete {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D t : Nat)
    (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) (ht : D ≤ t) :
    ∃ diam, diameterAt edge collector D t = some diam ∧ IsDiameter edge diam := by
  obtain ⟨agg, hagg, _⟩ :=
    TreeConvergecast.root_convergecast_complete edge collector D t symm (cover collector) ht
  have hres : diameterAt edge collector D t = some (foldMax (stage1HeightValue edge D) agg) := by
    rw [diameterAt_eq_map edge collector D t symm, hagg]
    rfl
  exact ⟨foldMax (stage1HeightValue edge D) agg, hres,
    diameterAt_sound edge collector D t symm conn cover _ hres⟩

theorem diameter_delivery_isSome_eq {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (u v : Fin n) :
    (delivery (maxProtocol edge) (diameterConfig edge collector D t) u v).isSome =
      (delivery (TreeConvergecast.protocol edge)
        (TreeConvergecast.config edge collector D t) u v).isSome := by
  rw [diameterConfig_eq_projectConfig edge collector D t symm]
  exact projectConfig_delivery_isSome edge (stage1HeightValue edge D)
    (TreeConvergecast.config edge collector D t) u v

theorem diameter_send_once {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) (D : Nat)
    (symm : ∀ a b, edge a b = edge b a)
    (t₁ t₂ : Nat) (u v₁ v₂ : Fin n) (m₁ m₂ : Nat)
    (h₁ : delivery (maxProtocol edge) (diameterConfig edge collector D t₁) u v₁ = some m₁)
    (h₂ : delivery (maxProtocol edge) (diameterConfig edge collector D t₂) u v₂ = some m₂) :
    t₁ = t₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
  rw [diameterConfig_eq_projectConfig edge collector D t₁ symm, projectConfig_delivery] at h₁
  rw [diameterConfig_eq_projectConfig edge collector D t₂ symm, projectConfig_delivery] at h₂
  cases hd₁ : delivery (TreeConvergecast.protocol edge)
      (TreeConvergecast.config edge collector D t₁) u v₁ with
  | none => rw [hd₁] at h₁; cases h₁
  | some a₁ =>
    cases hd₂ : delivery (TreeConvergecast.protocol edge)
        (TreeConvergecast.config edge collector D t₂) u v₂ with
    | none => rw [hd₂] at h₂; cases h₂
    | some a₂ =>
      rw [hd₁] at h₁
      rw [hd₂] at h₂
      change some (foldMax (stage1HeightValue edge D) a₁) = some m₁ at h₁
      change some (foldMax (stage1HeightValue edge D) a₂) = some m₂ at h₂
      injection h₁ with hm₁
      injection h₂ with hm₂
      obtain ⟨ht, hv, ha⟩ :=
        TreeConvergecast.send_once edge collector D t₁ t₂ u v₁ v₂ a₁ a₂ hd₁ hd₂
      refine ⟨ht, hv, ?_⟩
      rw [← hm₁, ← hm₂, ha]

theorem diameter_messages_eq {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) :
    messages (maxProtocol edge) (diameterSetup edge collector D) t =
      messages (TreeConvergecast.protocol edge)
        (TreeConvergecast.setupInput edge collector D) t := by
  rw [diameterSetup_eq_maxSetupOf edge collector D symm]
  exact messages_maxProtocol_eq edge (TreeConvergecast.setupInput edge collector D)
    (stage1HeightValue edge D) t

theorem diameter_messages_le {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a)
    (cover : BFS.CoversReachable edge collector D) :
    messages (maxProtocol edge) (diameterSetup edge collector D) t ≤
      TreeBroadcast.reachableCount edge collector - 1 := by
  rw [diameter_messages_eq edge collector D t symm]
  exact TreeConvergecast.messages_le_total edge collector D t symm cover

/-- End-to-end horizon-parameterized correctness theorem:
1. Every vertex completes Stage 1 with its exact root height and supplies that completed
   output to Stage 2.
2. For all `t ≥ D`, Stage 2 stably outputs the exact graph diameter.
3. The scalar traffic in either convergecast is bounded by the number of reachable nonroots
   in its tree. -/
theorem diameter_end_to_end {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (D t : Nat) (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge)
    (cover : ∀ r : Fin n, BFS.CoversReachable edge r D) :
    (∀ v : Fin n, ∃ h,
        heightAt edge v D D = some h ∧
        IsRootHeight edge v h ∧
        diameterSetup edge collector D v =
          maxSetupOf (TreeConvergecast.setupInput edge collector D v) h) ∧
    (∃ diam,
        (∀ t', D ≤ t' → diameterAt edge collector D t' = some diam) ∧
        IsDiameter edge diam) ∧
    (∀ r : Fin n, messages (maxProtocol edge) (heightSetup edge r D) D ≤
        TreeBroadcast.reachableCount edge r - 1) ∧
    messages (maxProtocol edge) (diameterSetup edge collector D) t ≤
      TreeBroadcast.reachableCount edge collector - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨h, hh, hsetup⟩ := stage1_completed_for_stage2 edge collector D symm v
    exact ⟨h, hh, heightAt_sound edge v D D symm (cover v) h hh, hsetup⟩
  · obtain ⟨diam, hdiam, his⟩ := diameterAt_complete edge collector D D symm conn cover (Nat.le_refl D)
    refine ⟨diam, ?_, his⟩
    intro t' ht'
    exact diameterAt_persistent edge collector D symm ht' diam hdiam
  · intro r
    exact height_messages_le edge r D D symm (cover r)
  · exact diameter_messages_le edge collector D t symm (cover collector)

/-! ## Finite-Graph Shortest-Path Bound and Roster-Based Schedule -/

/-- Every depth up to a discovered vertex's distance occurs along a shortest path. -/
private theorem vertex_at_depth {n : Nat} (e : Fin n → Fin n → Bool) (r v : Fin n)
    (d k : Nat) (h : BFS.AtDistance e r v d) (hk : k ≤ d) :
    ∃ u, BFS.AtDistance e r u k := by
  induction d generalizing v with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    exact ⟨v, h⟩
  | succ d ih =>
    by_cases hkd : k = d + 1
    · subst k
      exact ⟨v, h⟩
    · obtain ⟨u, _, _, _, hu⟩ := BFS.parent_at_discovery e r v d h
      exact ih u hu (by omega)

/-- A shortest path uses at most the number of other vertices in the known roster. -/
theorem distance_le_roster {n : Nat} (e : Fin n → Fin n → Bool) (r v : Fin n)
    {d : Nat} (h : BFS.AtDistance e r v d) : d ≤ n - 1 := by
  classical
  choose f hf using fun k : Fin (d + 1) => vertex_at_depth e r v d k.val h (by omega)
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hb := hf b
    rw [← hab] at hb
    exact TreeConvergecast.atDistance_unique (hf a) hb
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- The common discovery and aggregation horizon from the known roster. -/
def rosterHorizon (n : Nat) : Nat := n - 1

/-- The local size of the known roster supplies a discovery horizon independently of diameter. -/
theorem coversReachable_rosterHorizon {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) :
    BFS.CoversReachable e r (rosterHorizon n) := by
  intro v reachable
  obtain ⟨D, covers⟩ := BFSAllRoots.exists_cover_all e
  have someDist := (BFSAllRoots.distanceAt_isSome_at_cover e D v r (covers r)).mpr reachable
  rw [Option.isSome_iff_exists] at someDist
  obtain ⟨d, hd⟩ := someDist
  have shortest : BFS.AtDistance e r v d :=
    ((BFSAllRoots.distanceAt_eq_some_iff e D v r d).mp hd).2
  exact TreeBroadcast.walk_later shortest.1 (distance_le_roster e r v shortest)

/-- Roster-scheduled root height computation requiring no externally supplied diameter. -/
def scheduledHeight {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) : Option Nat :=
  heightAt edge root (rosterHorizon n) (rosterHorizon n)

/-- Roster-scheduled diameter computation requiring no externally supplied diameter. -/
def scheduledDiameter {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n) : Option Nat :=
  diameterAt edge collector (rosterHorizon n) (rosterHorizon n)

theorem scheduledHeight_correct {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (symm : ∀ a b, edge a b = edge b a) :
    ∃ h, scheduledHeight edge root = some h ∧ IsRootHeight edge root h :=
  heightAt_complete edge root (rosterHorizon n) (rosterHorizon n) symm
    (coversReachable_rosterHorizon edge root) (Nat.le_refl _)

theorem scheduledDiameter_correct {n : Nat} (edge : Fin n → Fin n → Bool) (collector : Fin n)
    (symm : ∀ a b, edge a b = edge b a) (conn : Connected edge) :
    ∃ diam, scheduledDiameter edge collector = some diam ∧ IsDiameter edge diam :=
  diameterAt_complete edge collector (rosterHorizon n) (rosterHorizon n) symm conn
    (coversReachable_rosterHorizon edge) (Nat.le_refl _)

end DistributedAlgorithms.BFSDiameter
