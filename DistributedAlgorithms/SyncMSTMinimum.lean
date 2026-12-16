import DistributedAlgorithms.Synchronous
import DistributedAlgorithms.IOA.AsyncGHSCut
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace DistributedAlgorithms.SyncMSTMinimum

/-!
# Synchronous GHS Phase Minimum Outgoing Edge Selection

Formalizes one synchronous GHS phase subroutine on a finite connected graph `G`
over `Fin n` with ordered edge weights `w : Sym2 (Fin n) → W`, given a valid
bounded-depth rooted forest of old fragments (`parent`, `label`, `depth`) with
shared depth bound `D`.

Round 1 exchanges fragment labels on all physical edges so each node computes
its lightest incident crossing edge locally. In subsequent rounds, each nonroot
node `v` sends a single tagged report (even when `none`) to its parent at clock
`1 + D - depth v`, and each parent folds incoming reports with its local
candidate. At state `D + 1`, every fragment root holds the lightest outgoing
edge of its fragment, or `none` iff no outgoing edge exists. Converting all
simultaneously selected edges to undirected edges preserves `GHS.HasLightestCuts`,
and, for distinct weights, the forest invariant and MST agreement once connected.
-/

/-! ## Oriented Candidates and Minimum Fold -/

/-- An oriented edge candidate carrying its own incident edge weight. -/
structure Candidate (n : Nat) (W : Type) where
  src : Fin n
  dst : Fin n
  weight : W
  deriving DecidableEq

variable {W : Type} [LinearOrder W]

def better {n : Nat} (a b : Candidate n W) : Candidate n W :=
  if a.weight ≤ b.weight then a else b

def pick {n : Nat} : Option (Candidate n W) → Option (Candidate n W) → Option (Candidate n W)
  | none, y => y
  | some a, none => some a
  | some a, some b => some (better a b)

def foldPick {n : Nat} (acc : Option (Candidate n W)) (xs : List (Option (Candidate n W))) :
    Option (Candidate n W) :=
  xs.foldl pick acc

@[simp] theorem foldPick_cons {n : Nat} (acc x : Option (Candidate n W))
    (xs : List (Option (Candidate n W))) :
    foldPick acc (x :: xs) = foldPick (pick acc x) xs := rfl

@[simp] theorem pick_none_right {n : Nat} (x : Option (Candidate n W)) : pick x none = x := by
  cases x <;> rfl

theorem pick_eq_none {n : Nat} {x y : Option (Candidate n W)} :
    pick x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [pick]

theorem pick_mem {n : Nat} {x y : Option (Candidate n W)} {c : Candidate n W}
    (h : pick x y = some c) : x = some c ∨ y = some c := by
  cases x with
  | none => exact Or.inr (by simpa [pick] using h)
  | some a =>
    cases y with
    | none => exact Or.inl (by simpa [pick] using h)
    | some b =>
      simp only [pick, better, Option.some.injEq] at h
      by_cases hab : a.weight ≤ b.weight
      · left; simp [hab] at h; rw [h]
      · right; simp [hab] at h; rw [h]

theorem pick_le_left {n : Nat} {x y : Option (Candidate n W)} {a c : Candidate n W}
    (h : pick x y = some c) (hx : x = some a) : c.weight ≤ a.weight := by
  subst hx
  cases y with
  | none =>
    simp only [pick, Option.some.injEq] at h
    subst h
    exact le_rfl
  | some b =>
    simp only [pick, better, Option.some.injEq] at h
    by_cases hab : a.weight ≤ b.weight
    · simp [hab] at h; subst h; exact le_rfl
    · simp [hab] at h; subst h; exact le_of_lt (lt_of_not_ge hab)

theorem pick_le_right {n : Nat} {x y : Option (Candidate n W)} {b c : Candidate n W}
    (h : pick x y = some c) (hy : y = some b) : c.weight ≤ b.weight := by
  subst hy
  cases x with
  | none =>
    simp only [pick, Option.some.injEq] at h
    subst h
    exact le_rfl
  | some a =>
    simp only [pick, better, Option.some.injEq] at h
    by_cases hab : a.weight ≤ b.weight
    · simp [hab] at h; subst h; exact hab
    · simp [hab] at h; subst h; exact le_rfl

theorem foldPick_eq_none {n : Nat} (acc : Option (Candidate n W))
    (xs : List (Option (Candidate n W))) :
    foldPick acc xs = none ↔ acc = none ∧ ∀ x ∈ xs, x = none := by
  induction xs generalizing acc with
  | nil => simp [foldPick]
  | cons x xs ih =>
    rw [foldPick_cons, ih (pick acc x), pick_eq_none]
    constructor
    · rintro ⟨⟨hacc, hx⟩, hxs⟩
      refine ⟨hacc, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hxs y hy'
    · rintro ⟨hacc, hxs⟩
      exact ⟨⟨hacc, hxs x (by simp)⟩, fun y hy => hxs y (by simp [hy])⟩

theorem foldPick_all_none {n : Nat} (acc : Option (Candidate n W))
    (xs : List (Option (Candidate n W))) (h : ∀ x ∈ xs, x = none) :
    foldPick acc xs = acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [foldPick_cons, h x (by simp), pick_none_right]
    exact ih acc (fun y hy => h y (by simp [hy]))

theorem foldPick_mem {n : Nat} {acc : Option (Candidate n W)}
    {xs : List (Option (Candidate n W))} {c : Candidate n W}
    (h : foldPick acc xs = some c) : acc = some c ∨ some c ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons x xs ih =>
    rw [foldPick_cons] at h
    rcases ih h with hpick | hmem
    · rcases pick_mem hpick with hacc | hx
      · exact Or.inl hacc
      · exact Or.inr (by simp [hx])
    · exact Or.inr (by simp [hmem])

theorem foldPick_le {n : Nat} {acc : Option (Candidate n W)}
    {xs : List (Option (Candidate n W))} {c : Candidate n W}
    (h : foldPick acc xs = some c) :
    (∀ a, acc = some a → c.weight ≤ a.weight) ∧
    (∀ a, some a ∈ xs → c.weight ≤ a.weight) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨fun a ha => ?_, fun _ ha => by cases ha⟩
    have hac : a = c := Option.some.inj (ha.symm.trans h)
    subst hac
    exact le_rfl
  | cons x xs ih =>
    rw [foldPick_cons] at h
    obtain ⟨ihAcc, ihXs⟩ := ih h
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · cases hpick : pick acc x with
      | none =>
        have h1 := (pick_eq_none.mp hpick).1
        rw [ha] at h1
        cases h1
      | some d =>
        exact le_trans (ihAcc d hpick) (pick_le_left hpick ha)
    · rcases List.mem_cons.mp ha with hax | haxs
      · have hx : x = some a := hax.symm
        cases hpick : pick acc x with
        | none =>
          have h2 := (pick_eq_none.mp hpick).2
          rw [hx] at h2
          cases h2
        | some d =>
          exact le_trans (ihAcc d hpick) (pick_le_right hpick hx)
      · exact ihXs a haxs

/-! ## Rooted Fragment Forest and Descendants -/

/-- Local forest state distributed across processes at the start of a phase. -/
structure Forest (n : Nat) where
  parent : Fin n → Option (Fin n)
  label : Fin n → Fin n
  depth : Fin n → Nat

/-- Consistency of a bounded-depth rooted spanning forest in `G`. -/
structure ValidForest {n : Nat} (G : SimpleGraph (Fin n)) (D : Nat) (F : Forest n) : Prop where
  depth_le : ∀ v, F.depth v ≤ D
  root_iff : ∀ v, F.parent v = none ↔ F.label v = v
  parent_adj : ∀ {v p}, F.parent v = some p → G.Adj v p
  parent_label : ∀ {v p}, F.parent v = some p → F.label p = F.label v
  parent_depth : ∀ {v p}, F.parent v = some p → F.depth p + 1 = F.depth v

/-- `Descends parent r x` holds when `x` lies in the subtree rooted at `r`. -/
inductive Descends {n : Nat} (parent : Fin n → Option (Fin n)) : Fin n → Fin n → Prop
  | refl (v : Fin n) : Descends parent v v
  | step {r c x : Fin n} : parent c = some r → Descends parent c x → Descends parent r x

theorem descends_iff {n : Nat} {parent : Fin n → Option (Fin n)} {r x : Fin n} :
    Descends parent r x ↔ x = r ∨ ∃ u, parent u = some r ∧ Descends parent u x := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hpu hux => exact Or.inr ⟨_, hpu, hux⟩
  · rintro (rfl | ⟨u, hpu, hux⟩)
    · exact Descends.refl _
    · exact Descends.step hpu hux

theorem Descends.snoc {n : Nat} {parent : Fin n → Option (Fin n)} {r p x : Fin n}
    (hrp : Descends parent r p) (hpx : parent x = some p) : Descends parent r x := by
  induction hrp with
  | refl => exact Descends.step hpx (Descends.refl x)
  | step hpc _ ih => exact Descends.step hpc (ih hpx)

theorem descends_label {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {r x : Fin n}
    (h : Descends F.parent r x) : F.label x = F.label r := by
  induction h with
  | refl => rfl
  | step hpc _ ih =>
    rw [ih]
    exact (hF.parent_label hpc).symm

theorem descends_from_label_aux {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) :
    ∀ d : Nat, ∀ x : Fin n, F.depth x ≤ d → Descends F.parent (F.label x) x := by
  intro d
  induction d with
  | zero =>
    intro x hx
    cases hp : F.parent x with
    | none =>
      rw [(hF.root_iff x).mp hp]
      exact Descends.refl x
    | some p =>
      have hd := hF.parent_depth hp
      omega
  | succ d ih =>
    intro x hx
    cases hp : F.parent x with
    | none =>
      rw [(hF.root_iff x).mp hp]
      exact Descends.refl x
    | some p =>
      have hd := hF.parent_depth hp
      have hl := hF.parent_label hp
      have hdp : Descends F.parent (F.label p) p := ih p (by omega)
      rw [hl] at hdp
      exact Descends.snoc hdp hp

theorem descends_from_label {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) (x : Fin n) :
    Descends F.parent (F.label x) x :=
  descends_from_label_aux hF (F.depth x) x (Nat.le_refl _)

theorem descends_root_iff {n : Nat} {G : SimpleGraph (Fin n)} {D : Nat}
    {F : Forest n} (hF : ValidForest G D F) {r x : Fin n} (hr : F.label r = r) :
    Descends F.parent r x ↔ F.label x = r := by
  constructor
  · intro h
    rw [descends_label hF h, hr]
  · intro h
    rw [← h]
    exact descends_from_label hF x

/-! ## Synchronous Phase Protocol -/

/-- Local per-node input: own forest attributes and incident edge weights. -/
structure Input (n : Nat) (W : Type) where
  parent : Option (Fin n)
  label : Fin n
  depth : Nat
  incidentWeight : Fin n → W

/-- Tagged messages distinguish label exchanges, empty summaries, and non-sends. -/
inductive Msg (n : Nat) (W : Type) where
  | label (frag : Fin n)
  | report (best : Option (Candidate n W))
  deriving DecidableEq

/-- Local process state. -/
structure State (n : Nat) (W : Type) where
  clock : Nat
  parent : Option (Fin n)
  label : Fin n
  depth : Nat
  incidentWeight : Fin n → W
  best : Option (Candidate n W)

/-- Extract a crossing candidate from a round-1 neighbor label message. -/
def localCand {n : Nat} (v : Fin n) (st : State n W)
    (inbox : Fin n → Option (Msg n W)) (u : Fin n) : Option (Candidate n W) :=
  match inbox u with
  | some (Msg.label lbl) =>
    if lbl ≠ st.label then
      some { src := v, dst := u, weight := st.incidentWeight u }
    else
      none
  | _ => none

/-- Extract a reported candidate from a child's convergecast report message. -/
def reportCand {n : Nat} (inbox : Fin n → Option (Msg n W)) (u : Fin n) :
    Option (Candidate n W) :=
  match inbox u with
  | some (Msg.report cand) => cand
  | _ => none

/-- The synchronous minimum-outgoing-edge phase protocol. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) :
    Synchronous.Protocol n (Input n W) (State n W) (Msg n W) where
  edge := edge
  init := fun _ inp =>
    { clock := 0
      parent := inp.parent
      label := inp.label
      depth := inp.depth
      incidentWeight := inp.incidentWeight
      best := none }
  send := fun _ st recipient =>
    if st.clock = 0 then
      some (Msg.label st.label)
    else if st.clock = 1 + D - st.depth then
      match st.parent with
      | some p => if p = recipient then some (Msg.report st.best) else none
      | none => none
    else
      none
  update := fun v st inbox =>
    let nextBest :=
      if st.clock = 0 then
        foldPick none ((List.finRange n).map (localCand v st inbox))
      else
        foldPick st.best ((List.finRange n).map (reportCand inbox))
    { st with clock := st.clock + 1, best := nextBest }

def edgeMask {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → Fin n → Bool :=
  fun u v => decide (G.Adj u v)

def forestInput {n : Nat} (F : Forest n) (w : Sym2 (Fin n) → W) : Fin n → Input n W :=
  fun v =>
    { parent := F.parent v
      label := F.label v
      depth := F.depth v
      incidentWeight := fun u => w s(v, u) }

abbrev runPhase {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (t : Nat) : Fin n → State n W :=
  Synchronous.run (protocol (edgeMask G) D) (forestInput F w) t

/-- Final selected outgoing edge candidate held at node `r` at state `D + 1`. -/
def selected {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (r : Fin n) : Option (Candidate n W) :=
  (runPhase G D F w (D + 1) r).best

/-! ## Execution Invariants and Per-Port Delivery Timing -/

theorem run_clock {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((Synchronous.run (protocol edge D) inp t v).clock + 1 = t + 1)
    exact congrArg (· + 1) ih

theorem run_parent {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).parent = (inp v).parent := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((Synchronous.run (protocol edge D) inp t v).parent = (inp v).parent)
    exact ih

theorem run_depth {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat)
    (inp : Fin n → Input n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (protocol edge D) inp t v).depth = (inp v).depth := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((Synchronous.run (protocol edge D) inp t v).depth = (inp v).depth)
    exact ih

/-- Round 1 delivers each node's label along every incident physical edge. -/
theorem delivery_zero {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w 0) u v =
      if G.Adj u v then some (Msg.label (F.label u)) else none := by
  simp [Synchronous.delivery, runPhase, protocol, edgeMask, forestInput]

/-- After round 1, a node `u` delivers a report to `v` iff `v` is `u`'s parent
and the clock equals `1 + D - depth u`. -/
theorem delivery_succ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (u v : Fin n) :
    Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w (t + 1)) u v =
      if F.parent u = some v ∧ t + 1 = 1 + D - F.depth u then
        some (Msg.report (runPhase G D F w (t + 1) u).best)
      else none := by
  have hclk := run_clock (edgeMask G) D (forestInput F w) (t + 1) u
  have hpar := run_parent (edgeMask G) D (forestInput F w) (t + 1) u
  have hdep := run_depth (edgeMask G) D (forestInput F w) (t + 1) u
  unfold Synchronous.delivery
  dsimp only [protocol]
  rw [hclk, hpar, hdep]
  dsimp only [forestInput]
  simp only [ite_eq_right (Nat.succ_ne_zero t)]
  by_cases hcond : F.parent u = some v ∧ t + 1 = 1 + D - F.depth u
  · obtain ⟨hpu, ht⟩ := hcond
    have hadj : G.Adj u v := hF.parent_adj hpu
    simp [edgeMask, hadj, hpu, ht]
  · simp only [ite_eq_right hcond]
    by_cases ht : t + 1 = 1 + D - F.depth u
    · cases hpu : F.parent u with
      | none => simp [ht]
      | some p =>
        have hpv : p ≠ v := by
          intro heq
          subst heq
          exact hcond ⟨hpu, ht⟩
        simp [ht, hpv]
    · simp [ht]

/-! ## Round 1 Local Choice and Convergecast Induction -/

theorem localCand_zero {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) (v u : Fin n) :
    localCand v (runPhase G D F w 0 v)
      (fun x => Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w 0) x v) u =
    if G.Adj v u ∧ F.label u ≠ F.label v then
      some (⟨v, u, w s(v, u)⟩ : Candidate n W)
    else none := by
  simp only [localCand, delivery_zero]
  change (match (if G.Adj u v then some (Msg.label (F.label u) : Msg n W) else none) with
    | some (Msg.label lbl) =>
      if lbl ≠ F.label v then some (⟨v, u, w s(v, u)⟩ : Candidate n W) else none
    | _ => none) = _
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := G.adj_symm huv
    by_cases hlbl : F.label u ≠ F.label v <;> simp [huv, hvu, hlbl]
  · have hvu : ¬ G.Adj v u := fun h => huv (G.adj_symm h)
    simp [huv, hvu]

theorem best_one {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) (v : Fin n) :
    (runPhase G D F w 1 v).best =
      foldPick none ((List.finRange n).map (fun u =>
        if G.Adj v u ∧ F.label u ≠ F.label v then
          some (⟨v, u, w s(v, u)⟩ : Candidate n W)
        else none)) := by
  change foldPick none ((List.finRange n).map (localCand v (runPhase G D F w 0 v)
    (fun u => Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w 0) u v))) = _
  congr 1
  exact congrArg (fun fn => (List.finRange n).map fn) (funext (localCand_zero w v))

theorem round1_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) (v : Fin n) :
    (runPhase G D F w 1 v).best = none ↔ ∀ u, G.Adj v u → F.label u = F.label v := by
  rw [best_one, foldPick_eq_none]
  constructor
  · intro ⟨_, hxs⟩ u hvu
    have hnone := hxs _ (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    by_contra hne
    simp [hvu, hne] at hnone
  · intro hall
    refine ⟨rfl, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    by_cases hvu : G.Adj v u
    · simp [hvu, hall u hvu]
    · simp [hvu]

theorem round1_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) {v : Fin n} {c : Candidate n W}
    (h : (runPhase G D F w 1 v).best = some c) :
    c.src = v ∧ G.Adj c.src c.dst ∧ F.label c.dst ≠ F.label c.src ∧ c.weight = w s(c.src, c.dst) := by
  rw [best_one] at h
  rcases foldPick_mem h with hnone | hmem
  · cases hnone
  · rcases List.mem_map.mp hmem with ⟨u, _, hu⟩
    by_cases hcond : G.Adj v u ∧ F.label u ≠ F.label v
    · simp only [ite_eq_left hcond, Option.some.injEq] at hu
      subst hu
      exact ⟨rfl, hcond.1, hcond.2, rfl⟩
    · simp [hcond] at hu

theorem round1_minimal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) {v u : Fin n} {c : Candidate n W}
    (h : (runPhase G D F w 1 v).best = some c) (hvu : G.Adj v u) (hlbl : F.label u ≠ F.label v) :
    c.weight ≤ w s(v, u) := by
  rw [best_one] at h
  have hmem : some (⟨v, u, w s(v, u)⟩ : Candidate n W) ∈
      (List.finRange n).map (fun u =>
        if G.Adj v u ∧ F.label u ≠ F.label v then
          some (⟨v, u, w s(v, u)⟩ : Candidate n W)
        else none) :=
    List.mem_map.mpr ⟨u, List.mem_finRange u, by simp [hvu, hlbl]⟩
  exact (foldPick_le h).2 { src := v, dst := u, weight := w s(v, u) } hmem

theorem reportCand_succ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (v u : Fin n) :
    reportCand (fun x => Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w (t + 1)) x v) u =
      if F.parent u = some v ∧ t + 1 = 1 + D - F.depth u then
        (runPhase G D F w (t + 1) u).best
      else none := by
  simp only [reportCand, delivery_succ hF]
  by_cases hcond : F.parent u = some v ∧ t + 1 = 1 + D - F.depth u <;> simp [hcond]

theorem best_succ_succ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) (v : Fin n) :
    (runPhase G D F w (t + 2) v).best =
      foldPick (runPhase G D F w (t + 1) v).best
        ((List.finRange n).map (fun u =>
          if F.parent u = some v ∧ t + 1 = 1 + D - F.depth u then
            (runPhase G D F w (t + 1) u).best
          else none)) := by
  change (if (runPhase G D F w (t + 1) v).clock = 0 then
      foldPick none ((List.finRange n).map (localCand v (runPhase G D F w (t + 1) v)
        (fun u => Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w (t + 1)) u v)))
    else foldPick (runPhase G D F w (t + 1) v).best
      ((List.finRange n).map (reportCand (fun u =>
        Synchronous.delivery (protocol (edgeMask G) D) (runPhase G D F w (t + 1)) u v)))) = _
  rw [run_clock, ite_eq_right (Nat.succ_ne_zero t)]
  congr 1
  exact congrArg (fun fn => (List.finRange n).map fn) (funext (reportCand_succ hF w t v))

theorem best_succ_of_ne {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {t : Nat} {v : Fin n} (hne : t + 1 ≠ D - F.depth v) :
    (runPhase G D F w (t + 2) v).best = (runPhase G D F w (t + 1) v).best := by
  rw [best_succ_succ hF]
  apply foldPick_all_none
  intro x hx
  rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
  by_cases hcond : F.parent u = some v ∧ t + 1 = 1 + D - F.depth u
  · exfalso
    have hdep := hF.parent_depth hcond.1
    omega
  · simp [hcond]

theorem best_before {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {v : Fin n} : ∀ {t : Nat}, 1 ≤ t → t ≤ D - F.depth v →
      (runPhase G D F w t v).best = (runPhase G D F w 1 v).best := by
  intro t ht1 htle
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => rfl
    | succ t' =>
      rw [best_succ_of_ne hF w (by omega)]
      exact ih (by omega) (by omega)

theorem best_after {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {v : Fin n} (k : Nat) :
    (runPhase G D F w (1 + D - F.depth v + k) v).best =
      (runPhase G D F w (1 + D - F.depth v) v).best := by
  have hle := hF.depth_le v
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m, hm⟩ : ∃ m, 1 + D - F.depth v + k = m + 1 :=
      ⟨1 + D - F.depth v + k - 1, by omega⟩
    have hstep : 1 + D - F.depth v + (k + 1) = m + 2 := by omega
    rw [hstep, best_succ_of_ne hF w (by omega), ← hm]
    exact ih

theorem best_at_final {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) :
    (runPhase G D F w (D + 1) v).best =
      (runPhase G D F w (1 + D - F.depth v) v).best := by
  have hle := hF.depth_le v
  have heq : D + 1 = 1 + D - F.depth v + F.depth v := by omega
  rw [heq]
  exact best_after hF w (F.depth v)

/-- Subtree summary specification for `cand` at vertex `v`. -/
structure SubtreeBest {n : Nat} (G : SimpleGraph (Fin n)) (F : Forest n)
    (w : Sym2 (Fin n) → W) (v : Fin n) (cand : Option (Candidate n W)) : Prop where
  none_iff : cand = none ↔
    ∀ x y, Descends F.parent v x → G.Adj x y → F.label y = F.label x
  sound : ∀ c, cand = some c →
    Descends F.parent v c.src ∧ G.Adj c.src c.dst ∧
    F.label c.dst ≠ F.label c.src ∧ c.weight = w s(c.src, c.dst)
  minimal : ∀ c, cand = some c →
    ∀ x y, Descends F.parent v x → G.Adj x y → F.label y ≠ F.label x →
    c.weight ≤ w s(x, y)

theorem subtree_best {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    ∀ k : Nat, ∀ v : Fin n, D - F.depth v = k →
      SubtreeBest G F w v (runPhase G D F w (1 + k) v).best := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have hdep : F.depth v = D := by
      have := hF.depth_le v
      omega
    have hdesc : ∀ x, Descends F.parent v x → x = v := by
      intro x hx
      rcases descends_iff.mp hx with rfl | ⟨u, hpu, _⟩
      · rfl
      · have hd1 := hF.parent_depth hpu
        have hd2 := hF.depth_le u
        omega
    refine ⟨?_, ?_, ?_⟩
    · rw [round1_none_iff]
      constructor
      · intro h x y hdx hxy
        have hxv := hdesc x hdx
        subst hxv
        exact h y hxy
      · intro h y hvy
        exact h v y (Descends.refl v) hvy
    · intro c hc
      obtain ⟨hsrc, hadj, hlbl, hw⟩ := round1_sound w hc
      refine ⟨?_, hadj, hlbl, hw⟩
      rw [hsrc]
      exact Descends.refl v
    · intro c hc x y hdx hxy hlbl
      have hxv := hdesc x hdx
      subst hxv
      exact round1_minimal w hc hxy hlbl
  | succ k ih =>
    intro v hk
    have h1 : 1 + (k + 1) = k + 2 := by omega
    rw [h1, best_succ_succ hF, best_before hF w (by omega) (by omega)]
    have hchild : ∀ u : Fin n,
        (if F.parent u = some v ∧ k + 1 = 1 + D - F.depth u then
          (runPhase G D F w (k + 1) u).best
        else none) =
        if F.parent u = some v then (runPhase G D F w (1 + k) u).best else none := by
      intro u
      by_cases hpu : F.parent u = some v
      · have hdu := hF.parent_depth hpu
        have hkt : k + 1 = 1 + D - F.depth u := by omega
        have h1k : k + 1 = 1 + k := by omega
        rw [ite_eq_left (And.intro hpu hkt), ite_eq_left hpu, h1k]
      · simp [hpu]
    have hmap := congrArg (fun fn => (List.finRange n).map fn) (funext hchild)
    rw [hmap]
    refine ⟨?_, ?_, ?_⟩
    · rw [foldPick_eq_none, round1_none_iff]
      constructor
      · intro ⟨hlocal, hchildren⟩ x y hdx hxy
        rcases descends_iff.mp hdx with rfl | ⟨u, hpu, hux⟩
        · exact hlocal y hxy
        · have hdu := hF.parent_depth hpu
          have hsub := ih u (by omega)
          have hnone : (runPhase G D F w (1 + k) u).best = none := by
            apply hchildren
            exact List.mem_map.mpr ⟨u, List.mem_finRange u, by simp [hpu]⟩
          exact (hsub.none_iff.mp hnone) x y hux hxy
      · intro hall
        refine ⟨fun y hvy => hall v y (Descends.refl v) hvy, ?_⟩
        intro z hz
        rcases List.mem_map.mp hz with ⟨u, _, rfl⟩
        by_cases hpu : F.parent u = some v
        · simp only [ite_eq_left hpu]
          have hdu := hF.parent_depth hpu
          exact (ih u (by omega)).none_iff.mpr
            (fun x y hux hxy => hall x y (Descends.step hpu hux) hxy)
        · simp [hpu]
    · intro c hc
      rcases foldPick_mem hc with hlocal | hmem
      · obtain ⟨hsrc, hadj, hlbl, hw⟩ := round1_sound w hlocal
        refine ⟨?_, hadj, hlbl, hw⟩
        rw [hsrc]
        exact Descends.refl v
      · rcases List.mem_map.mp hmem with ⟨u, _, hu⟩
        by_cases hpu : F.parent u = some v
        · simp only [ite_eq_left hpu] at hu
          have hdu := hF.parent_depth hpu
          obtain ⟨hdesc, hadj, hlbl, hw⟩ := (ih u (by omega)).sound c hu
          exact ⟨Descends.step hpu hdesc, hadj, hlbl, hw⟩
        · simp [hpu] at hu
    · intro c hc x y hdx hxy hlbl
      obtain ⟨hleAcc, hleMem⟩ := foldPick_le hc
      rcases descends_iff.mp hdx with rfl | ⟨u, hpu, hux⟩
      · cases h1v : (runPhase G D F w 1 x).best with
        | none => exact False.elim (hlbl ((round1_none_iff w x).mp h1v y hxy))
        | some a => exact le_trans (hleAcc a h1v) (round1_minimal w h1v hxy hlbl)
      · have hdu := hF.parent_depth hpu
        have hsub := ih u (by omega)
        cases h1u : (runPhase G D F w (1 + k) u).best with
        | none => exact False.elim (hlbl ((hsub.none_iff.mp h1u) x y hux hxy))
        | some a =>
          have hmem : some a ∈ (List.finRange n).map
              (fun u => if F.parent u = some v then (runPhase G D F w (1 + k) u).best else none) :=
            List.mem_map.mpr ⟨u, List.mem_finRange u, by simp [hpu, h1u]⟩
          exact le_trans (hleMem a hmem) (hsub.minimal a h1u x y hux hxy hlbl)

theorem final_subtree_best {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (v : Fin n) : SubtreeBest G F w v (runPhase G D F w (D + 1) v).best := by
  have hle := hF.depth_le v
  have h1 : 1 + D - F.depth v = 1 + (D - F.depth v) := by omega
  rw [best_at_final hF w v, h1]
  exact subtree_best hF w (D - F.depth v) v rfl

/-! ## Fragment Selection Correctness and MST Safety Bridge -/

/-- A fragment root selects no edge iff no graph edge crosses out of its fragment. -/
theorem selected_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {r : Fin n} (hr : F.label r = r) :
    selected G D F w r = none ↔
      ∀ x y, F.label x = r → G.Adj x y → F.label y = r := by
  rw [selected, (final_subtree_best hF w r).none_iff]
  constructor
  · intro h x y hx hxy
    have hdx := (descends_root_iff hF hr).mpr hx
    rw [h x y hdx hxy, hx]
  · intro h x y hdx hxy
    have hx := (descends_root_iff hF hr).mp hdx
    rw [h x y hx hxy, hx]

/-- In a connected network an empty root report means the fragment spans the roster. -/
theorem selected_none_iff_spanning {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (connected : G.Connected) {r : Fin n} (hr : F.label r = r) :
    selected G D F w r = none ↔ ∀ x, F.label x = r := by
  rw [selected_none_iff hF w hr]
  refine ⟨?_, fun all _ y _ _ => all y⟩
  intro closed x
  by_contra outside
  let cut : Set (Fin n) := {v | F.label v = r}
  obtain ⟨path⟩ := connected.preconnected r x
  obtain ⟨dart, _, source, target⟩ := path.exists_boundary_dart cut hr outside
  exact target (closed dart.fst dart.snd source dart.adj)

/-- Any candidate selected by a fragment root is a minimum-weight outgoing edge
from that fragment's label fiber. -/
theorem selected_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {r : Fin n} (hr : F.label r = r) {c : Candidate n W}
    (hc : selected G D F w r = some c) :
    F.label c.src = r ∧ F.label c.dst ≠ r ∧ G.Adj c.src c.dst ∧
    c.weight = w s(c.src, c.dst) ∧
    ∀ x y, F.label x = r → F.label y ≠ r → G.Adj x y →
      w s(c.src, c.dst) ≤ w s(x, y) := by
  have hsub := final_subtree_best hF w r
  obtain ⟨hdesc, hadj, hlbl, hw⟩ := hsub.sound c hc
  have hsrc : F.label c.src = r := (descends_root_iff hF hr).mp hdesc
  refine ⟨hsrc, ?_, hadj, hw, ?_⟩
  · rw [← hsrc]
    exact hlbl
  · intro x y hx hy hxy
    have hdx := (descends_root_iff hF hr).mpr hx
    have hne : F.label y ≠ F.label x := by rw [hx]; exact hy
    have hle := hsub.minimal c hc x y hdx hxy hne
    rw [← hw]
    exact hle

/-- Undirected set of edges selected simultaneously by all fragment roots. -/
def selectedEdgeSet {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : Set (Sym2 (Fin n)) :=
  { e | ∃ r c, F.label r = r ∧ selected G D F w r = some c ∧ e = s(c.src, c.dst) }

/-- Undirected graph of all edges selected simultaneously in the phase. -/
def selectedGraph {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (selectedEdgeSet G D F w)

theorem selectedGraph_adj {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    {u v : Fin n} :
    (selectedGraph G D F w).Adj u v ↔
      ∃ r c, F.label r = r ∧ selected G D F w r = some c ∧ s(u, v) = s(c.src, c.dst) := by
  simp only [selectedGraph, SimpleGraph.fromEdgeSet_adj, selectedEdgeSet, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hmem, _⟩
    exact hmem
  · intro hmem
    refine ⟨hmem, ?_⟩
    rcases hmem with ⟨r, c, hr, hc, heq⟩
    have hadj := (selected_sound hF w hr hc).2.2.1
    have hne : c.src ≠ c.dst := G.ne_of_adj hadj
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne

/-- Every simultaneously selected undirected edge is lightest across its fragment cut. -/
theorem selectedGraph_hasLightestCuts {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    GHS.HasLightestCuts G w (selectedGraph G D F w) := by
  intro u v huv
  rcases (selectedGraph_adj hF w).mp huv with ⟨r, c, hr, hc, heq⟩
  obtain ⟨hsrc, hdst, hadj, _, hmin⟩ := selected_sound hF w hr hc
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨{ x | F.label x = r }, hsrc, hdst, hadj, fun x y hx hy hxy => hmin x y hx hy hxy⟩
  · refine ⟨{ x | F.label x ≠ r }, hdst, fun h => h hsrc, G.adj_symm hadj, ?_⟩
    intro x y hx hy hxy
    have hyr : F.label y = r := by
      by_contra hne
      exact hy hne
    have hle := hmin y x hyr hx (G.adj_symm hxy)
    have hswap1 : s(c.dst, c.src) = s(c.src, c.dst) := Sym2.eq_swap
    have hswap2 : s(x, y) = s(y, x) := Sym2.eq_swap
    rw [hswap1, hswap2]
    exact hle

/-- Composable cut-certification preservation across one synchronous phase. -/
theorem phase_preserves_cuts {n : Nat} {G prior : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w prior) :
    GHS.HasLightestCuts G w (prior ⊔ selectedGraph G D F w) := by
  intro u v huv
  rcases (SimpleGraph.sup_adj prior (selectedGraph G D F w) u v).mp huv with hprior | hsel
  · exact priorCertified hprior
  · exact selectedGraph_hasLightestCuts hF w hsel

/-- Adding all simultaneously selected edges to a certified prior forest preserves
acyclicity and yields a minimum spanning tree once connected. -/
theorem phase_preserves_mst [AddCommMonoid W] [IsOrderedCancelAddMonoid W] {n : Nat} {G prior : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    (network : G.Connected)
    (distinct : Set.InjOn w G.edgeSet)
    (hF : ValidForest G D F)
    (priorCertified : GHS.HasLightestCuts G w prior) :
    (prior ⊔ selectedGraph G D F w).IsAcyclic ∧
      ((prior ⊔ selectedGraph G D F w).Connected →
        GHS.IsMinimumTree G w (prior ⊔ selectedGraph G D F w)) := by
  have hcert := phase_preserves_cuts hF priorCertified
  have h := GHS.accepted_forest_and_agreement network distinct hcert
  exact ⟨h.1, fun hc => (h.2 hc).1⟩

/-! ## Exact Occupied Message Count -/

def directedPorts (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

def directedEdgeCount {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  Synchronous.occupied (directedPorts n) (fun uv => edgeMask G uv.1 uv.2)

def nonrootCount {n : Nat} (F : Forest n) : Nat :=
  Synchronous.occupied (List.finRange n) (fun u => (F.parent u).isSome)

theorem occupied_congr {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) :
    Synchronous.occupied xs f = Synchronous.occupied xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = g x := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [Synchronous.occupied] at hxs ⊢
    cases hgx : g x <;> simp [hx, hgx, hxs]

theorem occupied_eq_zero {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ x ∈ xs, f x = false) : Synchronous.occupied xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = false := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [Synchronous.occupied] at hxs ⊢
    simp [hx, hxs]

theorem occupied_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Bool) :
    Synchronous.occupied (xs.flatMap g) f =
      (xs.map (fun a => Synchronous.occupied (g a) f)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [Synchronous.occupied, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
    omega

theorem occupied_map {α β : Type} (xs : List α) (g : α → β) (f : β → Bool) :
    Synchronous.occupied (xs.map g) f = Synchronous.occupied xs (fun a => f (g a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Synchronous.occupied] at ih ⊢
    cases h : f (g x) <;> simp [List.map_cons, h, ih]

theorem sum_map_ite_eq_occupied {α : Type} (xs : List α) (f : α → Bool) :
    (xs.map (fun a => if f a then 1 else 0)).sum = Synchronous.occupied xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Synchronous.occupied] at ih ⊢
    cases hx : f x <;> simp [List.map_cons, List.sum_cons, hx] <;> omega

theorem occupied_add_disjoint {α : Type} {xs : List α} {f g : α → Bool}
    (hdisj : ∀ x ∈ xs, ¬ (f x = true ∧ g x = true)) :
    Synchronous.occupied xs f + Synchronous.occupied xs g =
      Synchronous.occupied xs (fun x => f x || g x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ (f x = true ∧ g x = true) := hdisj x (by simp)
    have hxs := ih (fun y hy => hdisj y (by simp [hy]))
    simp only [Synchronous.occupied] at hxs ⊢
    cases hf : f x <;> cases hg : g x
    · simp [hf, hg]; omega
    · simp [hf, hg]; omega
    · simp [hf, hg]; omega
    · exact False.elim (hx ⟨hf, hg⟩)

theorem occupied_eq_one_of_nodup {α : Type} [DecidableEq α] {xs : List α} {p : α}
    (hnodup : xs.Nodup) (hmem : p ∈ xs) :
    Synchronous.occupied xs (fun v => decide (p = v)) = 1 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    obtain ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    by_cases hpx : p = x
    · subst hpx
      have hzero : Synchronous.occupied xs (fun v => decide (p = v)) = 0 :=
        occupied_eq_zero (fun y hy => by
          by_cases hpy : p = y
          · subst hpy; exact False.elim (hxnot hy)
          · simp [hpy])
      simp only [Synchronous.occupied] at hzero ⊢
      simp [hzero]
    · have hmem' : p ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (hpx rfl)
        · exact hmem'
      have hone := ih hxs hmem'
      simp only [Synchronous.occupied] at hone ⊢
      simp [hpx, hone]

theorem roundMessages_zero {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (w : Sym2 (Fin n) → W) :
    Synchronous.roundMessages (protocol (edgeMask G) D) (runPhase G D F w 0) =
      directedEdgeCount G := by
  unfold Synchronous.roundMessages directedEdgeCount directedPorts
  apply occupied_congr
  intro uv _
  rw [delivery_zero]
  by_cases hadj : G.Adj uv.1 uv.2 <;> simp [edgeMask, hadj]

theorem roundMessages_succ {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (t : Nat) :
    Synchronous.roundMessages (protocol (edgeMask G) D) (runPhase G D F w (t + 1)) =
      Synchronous.occupied (List.finRange n)
        (fun u => (F.parent u).isSome && decide (t + 1 = 1 + D - F.depth u)) := by
  unfold Synchronous.roundMessages
  rw [occupied_flatMap, ← sum_map_ite_eq_occupied]
  apply congrArg List.sum
  congr 1
  funext u
  rw [occupied_map]
  cases hpu : F.parent u with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
    apply occupied_eq_zero
    intro v _
    rw [delivery_succ hF]
    simp [hpu]
  | some p =>
    by_cases ht : t + 1 = 1 + D - F.depth u
    · have htime : decide (t + 1 = 1 + D - F.depth u) = true := decide_eq_true ht
      simp only [Option.isSome_some, Bool.true_and, htime, ite_true]
      have hcongr :
          Synchronous.occupied (List.finRange n)
            (fun v => (Synchronous.delivery (protocol (edgeMask G) D)
              (runPhase G D F w (t + 1)) u v).isSome) =
          Synchronous.occupied (List.finRange n) (fun v => decide (p = v)) := by
        apply occupied_congr
        intro v _
        rw [delivery_succ hF]
        by_cases hpv : p = v <;> simp [hpu, ht, hpv]
      rw [hcongr]
      exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange p)
    · simp only [Option.isSome_some, Bool.true_and, ht, decide_false, Bool.false_eq_true, ite_false]
      apply occupied_eq_zero
      intro v _
      rw [delivery_succ hF]
      simp [hpu, ht]

theorem messages_up_to {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    ∀ k : Nat,
      Synchronous.messages (protocol (edgeMask G) D) (forestInput F w) (k + 1) =
        directedEdgeCount G +
          Synchronous.occupied (List.finRange n)
            (fun u => (F.parent u).isSome &&
              decide (1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ k)) := by
  intro k
  induction k with
  | zero =>
    change 0 + Synchronous.roundMessages (protocol (edgeMask G) D) (runPhase G D F w 0) = _
    rw [Nat.zero_add, roundMessages_zero]
    have hzero : Synchronous.occupied (List.finRange n)
        (fun u => (F.parent u).isSome &&
          decide (1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ 0)) = 0 :=
      occupied_eq_zero (fun u _ => by
        have h : ¬ (1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ 0) := by omega
        simp only [h, decide_false, Bool.and_false])
    rw [hzero, Nat.add_zero]
  | succ k ih =>
    change Synchronous.messages (protocol (edgeMask G) D) (forestInput F w) (k + 1) +
        Synchronous.roundMessages (protocol (edgeMask G) D) (runPhase G D F w (k + 1)) = _
    rw [ih, roundMessages_succ hF w k, Nat.add_assoc]
    congr 1
    rw [occupied_add_disjoint]
    · apply occupied_congr
      intro u _
      cases (F.parent u).isSome with
      | false => simp
      | true =>
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        omega
    · intro u _ ⟨h1, h2⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      omega

/-- Exact occupied message count over the `D + 1` rounds of a phase:
one label message per directed graph edge plus one report message per nonroot. -/
theorem messages_phase {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W) :
    Synchronous.messages (protocol (edgeMask G) D) (forestInput F w) (D + 1) =
      directedEdgeCount G + nonrootCount F := by
  rw [messages_up_to hF w D]
  congr 1
  unfold nonrootCount
  apply occupied_congr
  intro u _
  cases hpu : F.parent u with
  | none => simp
  | some p =>
    have hdu := hF.parent_depth hpu
    have hle := hF.depth_le u
    have hrange : 1 ≤ 1 + D - F.depth u ∧ 1 + D - F.depth u ≤ D := by omega
    simp [hrange]

end DistributedAlgorithms.SyncMSTMinimum
