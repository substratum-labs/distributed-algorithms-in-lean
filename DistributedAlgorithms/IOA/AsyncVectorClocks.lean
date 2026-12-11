import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
import DistributedAlgorithms.IOA.AsyncLamportClocks

/-!
# Chapter 18 — §18.3 Vector Clocks, Exact Causality & Charron-Bost Dimension Lower Bound

Formalizes Lynch (1996) §18.3, Fidge (1988), Mattern (1989), and Charron-Bost (1991):
1. **Vector Clock Order**: coordinatewise partial order `vcLe` and strict partial order `vcLt`
   on `Node → Nat`, with `vcMax` and `vcInc`.
2. **Vector Clock IOA Transformer** (`vectorProcess`, `vectorEndpoints`, `vectorNetwork`):
   augments any asynchronous point-to-point FIFO network `P : Endpoints G State M Input Output Local`
   with local vector clocks `Node → Nat` (incrementing own coordinate on every step, piggybacking
   the post-increment vector on sends, and taking coordinatewise `max` then incrementing own
   coordinate on receives).
3. **Mattern–Fidge Exact Causality Characterization**:
   - `vector_clock_projects_to_base`: erasing vector timestamps yields a valid base `FinExec P`.
   - `vector_clock_monotone`: local vector clocks are coordinatewise non-decreasing.
   - `vector_clock_lt_iff_hb`: **exact equivalence**
     `HB G ex.acts i j ↔ vcLt (eventVC ex i) (eventVC ex j)` (both soundness and completeness!).
   - `vector_clock_concurrent_iff_incomparable`: distinct events are concurrent iff their vector
     clocks are incomparable under `vcLe`.
4. **Charron-Bost (1991) Dimension Lower Bound**:
   - `crown_dimension_lower_bound`: no `k < n` vector-clock function `Fin k → Nat` can
     characterize an `n`-crown poset.
   - `vector_clock_dimension_lower_bound`: concrete `n`-process point-to-point FIFO execution
     (`n ≥ 2`) on `cbTopo n` proving that NO `k < n` coordinatewise-ordered `Fin k → Nat`
     timestamp assignment can characterize `HB` on all `n`-process executions.
-/

namespace DistributedAlgorithms.LogicalTime.VectorClocks

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.LogicalTime.LamportClocks

/-! ## §1. Vector Clock Partial Order (`vcLe`, `vcLt`, `vcMax`, `vcInc`) -/

/-- Coordinatewise `≤` on vector timestamps `V → Nat`. -/
def vcLe {V : Type} (u v : V → Nat) : Prop :=
  ∀ k : V, u k ≤ v k

/-- Strict coordinatewise `<` on vector timestamps: `u ≤ v` and `u k < v k` at some coordinate. -/
def vcLt {V : Type} (u v : V → Nat) : Prop :=
  vcLe u v ∧ ∃ k : V, u k < v k

/-- Coordinatewise maximum of two vector timestamps. -/
def vcMax {V : Type} (u v : V → Nat) : V → Nat :=
  fun k => max (u k) (v k)

/-- Increment coordinate `v` of a vector timestamp by `1`. -/
def vcInc {V : Type} [DecidableEq V] (v : V) (u : V → Nat) : V → Nat :=
  Function.update u v (u v + 1)

/-- Zero vector timestamp. -/
def vcZero {V : Type} : V → Nat := fun _ => 0

lemma vcLe_refl {V : Type} (u : V → Nat) : vcLe u u := fun _ => le_rfl

lemma vcLe_trans {V : Type} {u v w : V → Nat} (h1 : vcLe u v) (h2 : vcLe v w) : vcLe u w :=
  fun k => le_trans (h1 k) (h2 k)

lemma vcLe_antisymm {V : Type} {u v : V → Nat} (h1 : vcLe u v) (h2 : vcLe v u) : u = v :=
  funext fun k => Nat.le_antisymm (h1 k) (h2 k)

lemma vcLt_irrefl {V : Type} (u : V → Nat) : ¬ vcLt u u := by
  rintro ⟨_, k, hk⟩; exact Nat.lt_irrefl _ hk

lemma vcLt_trans {V : Type} {u v w : V → Nat} (h1 : vcLt u v) (h2 : vcLt v w) : vcLt u w :=
  ⟨vcLe_trans h1.1 h2.1, let ⟨k, hk⟩ := h1.2; ⟨k, Nat.lt_of_lt_of_le hk (h2.1 k)⟩⟩

lemma vcLt_of_le_of_lt {V : Type} {u v w : V → Nat} (h1 : vcLe u v) (h2 : vcLt v w) : vcLt u w :=
  ⟨vcLe_trans h1 h2.1, let ⟨k, hk⟩ := h2.2; ⟨k, Nat.lt_of_le_of_lt (h1 k) hk⟩⟩

lemma vcLt_of_lt_of_le {V : Type} {u v w : V → Nat} (h1 : vcLt u v) (h2 : vcLe v w) : vcLt u w :=
  ⟨vcLe_trans h1.1 h2, let ⟨k, hk⟩ := h1.2; ⟨k, Nat.lt_of_lt_of_le hk (h2 k)⟩⟩

lemma vcLe_vcMax_left {V : Type} (u v : V → Nat) : vcLe u (vcMax u v) :=
  fun _ => le_max_left _ _

lemma vcLe_vcMax_right {V : Type} (u v : V → Nat) : vcLe v (vcMax u v) :=
  fun _ => le_max_right _ _

lemma vcLe_vcInc {V : Type} [DecidableEq V] (v : V) (u : V → Nat) : vcLe u (vcInc v u) := by
  intro k
  by_cases hk : k = v
  · subst hk; simp [vcInc]
  · simp [vcInc, hk]

lemma vcLt_vcInc {V : Type} [DecidableEq V] (v : V) (u : V → Nat) : vcLt u (vcInc v u) :=
  ⟨vcLe_vcInc v u, v, by simp [vcInc]⟩

/-! ## §2. Vector Clock IOA Transformer (`vectorProcess`, `vectorEndpoints`, `vectorNetwork`) -/

section Transformer

variable {Node Edge M Input Output Local : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- Strip the piggybacked vector clock from a stamped action. -/
def stripVCAct (a : Action Node Edge (M × (Node → Nat)) Input Output Local) :
    Action Node Edge M Input Output Local :=
  match a with
  | .invoke u x => .invoke u x
  | .respond u y => .respond u y
  | .stop u => .stop u
  | .internal u d => .internal u d
  | .send e m => .send e m.1
  | .receive e m => .receive e m.1

lemma stripVCAct_role (G : Topology Node Edge) (v : Node)
    (a : Action Node Edge (M × (Node → Nat)) Input Output Local) :
    PointToPoint.role G (.inl v) (stripVCAct a) = PointToPoint.role G (.inl v) a := by
  cases a <;> rfl

omit [DecidableEq Node] [DecidableEq Edge] in
lemma stripVCAct_owner (G : Topology Node Edge)
    (a : Action Node Edge (M × (Node → Nat)) Input Output Local) :
    owner G (stripVCAct a) = owner G a := by
  cases a <;> rfl

/-- Vector-clock-augmented process automaton for node `v`. -/
def vectorProcess (P : Endpoints G State M Input Output Local) (v : Node) :
    Automaton (State v × (Node → Nat)) (Action Node Edge (M × (Node → Nat)) Input Output Local) where
  role a := PointToPoint.role G (.inl v) a
  initial s := (P.process v).initial s.1 ∧ s.2 = vcZero
  initialized := by
    obtain ⟨s0, hs0⟩ := (P.process v).initialized
    exact ⟨(s0, vcZero), hs0, rfl⟩
  step s a s' :=
    match a with
    | .send e (m, tag) =>
        G.source e = v ∧ (P.process v).step s.1 (.send e m) s'.1 ∧
        s'.2 = vcInc v s.2 ∧ tag = s'.2
    | .receive e (m, tag) =>
        G.target e = v ∧ (P.process v).step s.1 (.receive e m) s'.1 ∧
        s'.2 = vcInc v (vcMax s.2 tag)
    | .invoke u x =>
        u = v ∧ (P.process v).step s.1 (.invoke u x) s'.1 ∧ s'.2 = vcInc v s.2
    | .respond u y =>
        u = v ∧ (P.process v).step s.1 (.respond u y) s'.1 ∧ s'.2 = vcInc v s.2
    | .stop u =>
        u = v ∧ (P.process v).step s.1 (.stop u) s'.1 ∧ s'.2 = vcInc v s.2
    | .internal u d =>
        u = v ∧ (P.process v).step s.1 (.internal u d) s'.1 ∧ s'.2 = vcInc v s.2
  step_labeled := by
    intro s a s' hStep
    cases a with
    | send e mt =>
      rcases mt with ⟨m, tag⟩
      rcases hStep with ⟨hSrc, _, _, _⟩
      simp [PointToPoint.role, PointToPoint.control, hSrc]
    | receive e mt =>
      rcases mt with ⟨m, tag⟩
      rcases hStep with ⟨hTgt, _, _⟩
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hTgt]
    | invoke u x => rcases hStep with ⟨rfl, _, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | respond u y => rcases hStep with ⟨rfl, _, _⟩; simp [PointToPoint.role, PointToPoint.control]
    | stop u => rcases hStep with ⟨rfl, _, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | internal u d => rcases hStep with ⟨rfl, _, _⟩; simp [PointToPoint.role, PointToPoint.control]
  input_enabled := by
    intro s a hInp
    have hBaseInp : (P.process v).role (stripVCAct a) = .input := by
      rw [P.interface v, stripVCAct_role]; exact hInp
    obtain ⟨s1', hBaseStep⟩ := (P.process v).input_enabled s.1 (stripVCAct a) hBaseInp
    cases a with
    | invoke u x =>
      have hu : u = v := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using hInp
      exact ⟨(s1', vcInc v s.2), hu, hBaseStep, rfl⟩
    | stop u =>
      have hu : u = v := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using hInp
      exact ⟨(s1', vcInc v s.2), hu, hBaseStep, rfl⟩
    | receive e mt =>
      rcases mt with ⟨m, tag⟩
      have hTgt : G.target e = v := by
        simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using hInp
      exact ⟨(s1', vcInc v (vcMax s.2 tag)), hTgt, hBaseStep, rfl⟩
    | respond u y =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hInp
      split_ifs at hInp
    | internal u d =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hInp
      split_ifs at hInp
    | send e mt =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hInp
      split_ifs at hInp

/-- Vector-clock endpoints wrapping `P`. -/
def vectorEndpoints (P : Endpoints G State M Input Output Local) :
    Endpoints G (fun v => State v × (Node → Nat)) (M × (Node → Nat)) Input Output Local where
  process v := vectorProcess P v
  interface _ _ := rfl

/-- Vector-clock network wrapping `P`. -/
noncomputable def vectorNetwork (P : Endpoints G State M Input Output Local) :=
  PointToPoint.network (vectorEndpoints P)

/-- Local vector clock of node `v` at configuration index `t ≤ ex.acts.length`. -/
def nodeVC {P : Endpoints G State M Input Output Local} (ex : FinExec (vectorEndpoints P))
    (t : Fin (ex.acts.length + 1)) (v : Node) : Node → Nat :=
  (ex.nodeAt t v).2

/-- Post-event vector timestamp of event `i` in a vector-clock execution `ex`. -/
def eventVC {P : Endpoints G State M Input Output Local} (ex : FinExec (vectorEndpoints P))
    (i : Fin ex.acts.length) : Node → Nat :=
  nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (owner G ex.acts[i.1])

/-- Erase vector timestamps from a configuration of `vectorEndpoints P`. -/
def projectVCState
    (cfg : (c : Component Node Edge) → LocalState (fun v => State v × (Node → Nat)) (M × (Node → Nat)) c) :
    (c : Component Node Edge) → LocalState State M c := fun c =>
  match c with
  | .inl v => (cfg (.inl v)).1
  | .inr e => (cfg (.inr e)).map Prod.fst

/-- **Projection Theorem**: erasing vector clocks from any `FinExec (vectorEndpoints P)` yields a
valid base `FinExec P` with identical underlying actions and projected configurations. -/
theorem vector_clock_projects_to_base {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) :
    ∃ base : FinExec P,
      ∃ hActs : base.acts = ex.acts.map stripVCAct,
      (∀ t : Fin (ex.acts.length + 1),
        base.states ⟨t.1, by rw [hActs, List.length_map]; exact t.2⟩ = projectVCState (ex.states t)) := by
  let acts' := ex.acts.map stripVCAct
  have hLen : acts'.length = ex.acts.length := List.length_map _
  refine ⟨{
    acts := acts'
    states := fun t => projectVCState (ex.states ⟨t.1, by omega⟩)
    init := by
      intro c
      cases c with
      | inl v => exact (ex.init (.inl v)).1
      | inr e =>
        have h0 : ex.states 0 (.inr e) = [] := ex.init (.inr e)
        show (ex.states 0 (.inr e)).map Prod.fst = []
        rw [h0]; rfl
    step := by
      intro i
      have hi : i.1 < ex.acts.length := by omega
      have hStep := ex.step ⟨i.1, hi⟩
      have hActEq : acts'[i.1]'i.2 = stripVCAct ex.acts[i.1] := List.getElem_map _
      refine ⟨?_, ?_⟩
      · rw [hActEq]
        intro hAbs
        have hAll := (familyRole_absent_iff (A := family P) (stripVCAct ex.acts[i.1])).mp hAbs
        apply hStep.1
        rw [familyRole_absent_iff]
        intro c
        have hc := hAll c
        cases c with
        | inl v =>
          rw [family_role] at hc ⊢
          simpa [vectorEndpoints, vectorProcess, stripVCAct_role] using hc
        | inr e =>
          rw [family_role] at hc ⊢
          cases hA : ex.acts[i.1] <;> simp [hA, stripVCAct] at hc ⊢ <;> exact hc
      · intro c
        rw [hActEq]
        have hc := hStep.2 c
        cases c with
        | inl v =>
          by_cases hAbs : (family P (.inl v)).role (stripVCAct ex.acts[i.1]) = .absent
          · have hAbsV : (family (vectorEndpoints P) (.inl v)).role ex.acts[i.1] = .absent := by
              simpa [family, vectorEndpoints, vectorProcess, P.interface v, stripVCAct_role] using hAbs
            simp only [Participates, hAbs, ↓reduceIte]
            simp only [Participates, hAbsV, ↓reduceIte] at hc
            exact congrArg Prod.fst hc
          · have hPartV : (family (vectorEndpoints P) (.inl v)).role ex.acts[i.1] ≠ .absent := by
              intro h; apply hAbs
              simpa [family, vectorEndpoints, vectorProcess, P.interface v, stripVCAct_role] using h
            simp only [Participates, hAbs, ↓reduceIte]
            simp only [Participates, hPartV, ↓reduceIte] at hc
            cases hA : ex.acts[i.1] with
            | send e mt => rcases mt with ⟨m, tag⟩; rw [hA] at hc; exact hc.2.1
            | receive e mt => rcases mt with ⟨m, tag⟩; rw [hA] at hc; exact hc.2.1
            | invoke u x => rw [hA] at hc; exact hc.2.1
            | respond u y => rw [hA] at hc; exact hc.2.1
            | stop u => rw [hA] at hc; exact hc.2.1
            | internal u d => rw [hA] at hc; exact hc.2.1
        | inr e =>
          have hW := ex.wire_step_at ⟨i.1, hi⟩ e
          cases hA : ex.acts[i.1] with
          | send d mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hW
            by_cases hde : d = e
            · subst hde
              simp only [↓reduceIte] at hW
              simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, stripVCAct, ↓reduceIte, reduceCtorEq]
              refine ⟨(.send, m), rfl, ?_⟩
              show (ex.wireAt ⟨i.1 + 1, _⟩ d).map Prod.fst = (ex.wireAt ⟨i.1, _⟩ d).map Prod.fst ++ [m]
              rw [hW]; simp
            · simp only [hde, ↓reduceIte] at hW
              have hAbs : (family P (.inr e)).role (stripVCAct (.send d (m, tag))) = .absent := by
                simp [family, fifo, LabeledFIFO.channel, port, stripVCAct, hde]
              simp only [Participates, hAbs, ↓reduceIte]
              exact congrArg (List.map Prod.fst) hW
          | receive d mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hW
            by_cases hde : d = e
            · subst hde
              simp only [↓reduceIte] at hW
              simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, stripVCAct, ↓reduceIte, reduceCtorEq]
              refine ⟨(.receive, m), rfl, rfl, ?_⟩
              show (ex.wireAt ⟨i.1, _⟩ d).map Prod.fst = m :: (ex.wireAt ⟨i.1 + 1, _⟩ d).map Prod.fst
              rw [hW]; rfl
            · simp only [hde, ↓reduceIte] at hW
              have hAbs : (family P (.inr e)).role (stripVCAct (.receive d (m, tag))) = .absent := by
                simp [family, fifo, LabeledFIFO.channel, port, stripVCAct, hde]
              simp only [Participates, hAbs, ↓reduceIte]
              exact congrArg (List.map Prod.fst) hW
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            rw [hA] at hW
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, stripVCAct, ↓reduceIte]
            exact congrArg (List.map Prod.fst) hW
  }, rfl, fun _ => rfl⟩

/-! ## §3. Local Step Rules & Monotonicity -/

private lemma vc_step_owner {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) :
    let v := owner G ex.acts[i.1]
    match ex.acts[i.1] with
    | .send _ (_, tag) =>
        nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v = vcInc v (nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v) ∧
        tag = nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v
    | .receive _ (_, tag) =>
        nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v = vcInc v (vcMax (nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v) tag)
    | _ =>
        nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v = vcInc v (nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v) := by
  have hStep := ex.node_step_at i (owner G ex.acts[i.1])
  simp only [↓reduceIte] at hStep
  cases hA : ex.acts[i.1] with
  | send e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hStep
    exact ⟨hStep.2.2.1, hStep.2.2.2⟩
  | receive e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hStep
    exact hStep.2.2
  | invoke u x => rw [hA] at hStep; exact hStep.2.2
  | respond u y => rw [hA] at hStep; exact hStep.2.2
  | stop u => rw [hA] at hStep; exact hStep.2.2
  | internal u d => rw [hA] at hStep; exact hStep.2.2

private lemma vc_step_other {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) {v : Node}
    (hne : v ≠ owner G ex.acts[i.1]) :
    nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v = nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v := by
  have hStep := ex.node_step_at i v
  simp only [Ne.symm hne, ↓reduceIte] at hStep
  exact congrArg Prod.snd hStep

private lemma vc_step_le {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) (v : Node) :
    vcLe (nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ v) (nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ v) := by
  by_cases hv : v = owner G ex.acts[i.1]
  · subst hv
    have hO := vc_step_owner ex i
    cases hA : ex.acts[i.1] with
    | send e mt =>
      rcases mt with ⟨m, tag⟩
      rw [hA] at hO; rw [hO.1]; exact vcLe_vcInc _ _
    | receive e mt =>
      rcases mt with ⟨m, tag⟩
      rw [hA] at hO; rw [hO]; exact vcLe_trans (vcLe_vcMax_left _ _) (vcLe_vcInc _ _)
    | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
      rw [hA] at hO; rw [hO]; exact vcLe_vcInc _ _
  · rw [vc_step_other ex i hv]; exact vcLe_refl _

/-- **Vector Clock Monotonicity**: local vector clocks are coordinatewise non-decreasing along any execution. -/
theorem vector_clock_monotone {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (v : Node)
    {t1 t2 : Fin (ex.acts.length + 1)} (hle : t1.1 ≤ t2.1) :
    vcLe (nodeVC ex t1 v) (nodeVC ex t2 v) := by
  rcases t1 with ⟨a, ha⟩
  rcases t2 with ⟨b, hb⟩
  dsimp only at hle
  induction b, hle using Nat.le_induction with
  | base => exact vcLe_refl _
  | succ m _ ih =>
    have hmLt : m < ex.acts.length := Nat.lt_of_succ_lt_succ hb
    exact vcLe_trans (ih (Nat.lt_succ_of_lt hmLt)) (vc_step_le ex ⟨m, hmLt⟩ v)

private lemma vc_step_owner_strict {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) :
    vcLt (nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (owner G ex.acts[i.1])) (eventVC ex i) := by
  unfold eventVC
  have hO := vc_step_owner ex i
  cases hA : ex.acts[i.1] with
  | send e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hO; rw [hO.1]; exact vcLt_vcInc _ _
  | receive e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hO; rw [hO]
    exact vcLt_of_le_of_lt (vcLe_vcMax_left _ _) (vcLt_vcInc _ _)
  | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
    rw [hA] at hO; rw [hO]; exact vcLt_vcInc _ _

private lemma eventVC_self_strict_inc {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) :
    nodeVC ex ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (owner G ex.acts[i.1]) (owner G ex.acts[i.1]) <
      eventVC ex i (owner G ex.acts[i.1]) := by
  unfold eventVC
  have hO := vc_step_owner ex i
  cases hA : ex.acts[i.1] with
  | send e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hO; rw [hO.1]; simp [vcInc]
  | receive e mt =>
    rcases mt with ⟨m, tag⟩
    rw [hA] at hO; rw [hO]; simp only [vcInc, Function.update_self, vcMax]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
    rw [hA] at hO; rw [hO]; simp [vcInc]

private lemma eventVC_self_pos {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i : Fin ex.acts.length) :
    0 < eventVC ex i (owner G ex.acts[i.1]) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (eventVC_self_strict_inc ex i)

/-! ## §4. Mattern–Fidge Exact Causality Characterization (`vector_clock_lt_iff_hb`) -/

private lemma hbStep_imp_vcLt {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) {i j : Fin ex.acts.length}
    (hStep : HBStep G ex.acts i j) :
    vcLt (eventVC ex i) (eventVC ex j) := by
  rcases hStep with ⟨hlt, hOwn⟩ | ⟨_, e, ms, mr, hSend, hRecv, hRank⟩
  · -- Same process: `eventVC i = nodeVC (i+1) v ≤ nodeVC j v < eventVC j`
    have hLe := vector_clock_monotone ex (owner G ex.acts[j.1]) (t1 := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (t2 := ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (Nat.succ_le_of_lt hlt)
    have hEq : eventVC ex i = nodeVC ex ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (owner G ex.acts[j.1]) := by
      unfold eventVC; rw [hOwn]
    rw [hEq]
    exact vcLt_of_le_of_lt hLe (vc_step_owner_strict ex j)
  · -- Send-receive edge: match via FIFO so `ms = mr`!
    obtain ⟨s, _, hSendS, hRankS, _⟩ := ex.fifo_matching_send hRecv
    have hsi : s = i := by
      by_contra hNe
      have hRankNe : sendRank e ex.acts s.1 ≠ sendRank e ex.acts i.1 := by
        rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with hlt | hgt
        · have hSub : ex.acts.take i.1 = ex.acts.take s.1 ++ [ex.acts[s.1]] ++ (ex.acts.take i.1).drop (s.1 + 1) :=
            calc ex.acts.take i.1
                = (ex.acts.take i.1).take (s.1 + 1) ++ (ex.acts.take i.1).drop (s.1 + 1) :=
                  (List.take_append_drop _ _).symm
              _ = ex.acts.take (s.1 + 1) ++ (ex.acts.take i.1).drop (s.1 + 1) := by
                  rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
              _ = ex.acts.take s.1 ++ [ex.acts[s.1]] ++ (ex.acts.take i.1).drop (s.1 + 1) := by
                  rw [List.take_succ_eq_append_getElem s.2]
          unfold sendRank
          rw [hSub, List.filter_append, List.filter_append, List.length_append, List.length_append, hSendS]
          simp; omega
        · have hSub : ex.acts.take s.1 = ex.acts.take i.1 ++ [ex.acts[i.1]] ++ (ex.acts.take s.1).drop (i.1 + 1) :=
            calc ex.acts.take s.1
                = (ex.acts.take s.1).take (i.1 + 1) ++ (ex.acts.take s.1).drop (i.1 + 1) :=
                  (List.take_append_drop _ _).symm
              _ = ex.acts.take (i.1 + 1) ++ (ex.acts.take s.1).drop (i.1 + 1) := by
                  rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hgt)]
              _ = ex.acts.take i.1 ++ [ex.acts[i.1]] ++ (ex.acts.take s.1).drop (i.1 + 1) := by
                  rw [List.take_succ_eq_append_getElem i.2]
          unfold sendRank
          rw [hSub, List.filter_append, List.filter_append, List.length_append, List.length_append, hSend]
          simp; omega
      exact hRankNe (hRankS.trans hRank.symm)
    subst hsi
    rw [hSend] at hSendS
    injection hSendS with _ hMsgEq
    subst hMsgEq
    rcases ms with ⟨m, tag⟩
    have hOS := vc_step_owner ex s
    rw [hSend] at hOS
    have hTagEq : tag = eventVC ex s := by
      unfold eventVC; rw [hSend]; exact hOS.2
    have hOR := vc_step_owner ex j
    rw [hRecv] at hOR
    have hEvJ : eventVC ex j = vcInc (owner G ex.acts[j.1])
        (vcMax (nodeVC ex ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (owner G ex.acts[j.1])) tag) := by
      unfold eventVC; rw [hRecv]; exact hOR
    rw [hEvJ, ← hTagEq]
    exact vcLt_of_le_of_lt (vcLe_vcMax_right _ _) (vcLt_vcInc _ _)

/-- Soundness direction (`HB → vcLt`): if `i` happened before `j`, then `eventVC ex i < eventVC ex j`. -/
private lemma hb_imp_vcLt {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) {i j : Fin ex.acts.length}
    (hHB : HB G ex.acts i j) :
    vcLt (eventVC ex i) (eventVC ex j) := by
  induction hHB with
  | single hStep => exact hbStep_imp_vcLt ex hStep
  | tail _ hStep ih => exact vcLt_trans ih (hbStep_imp_vcLt ex hStep)

/-- **Causal Dependency Witness Invariant**:
Whenever `(nodeVC ex t w) u > 0` at configuration `t`, there exists a `u`-owned event `k < t`
whose own coordinate `(eventVC ex k) u` equals `(nodeVC ex t w) u`, together with a `w`-owned
event `m < t` such that `k = m ∨ HB G ex.acts k m`. -/
private lemma vc_entry_witness {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) :
    ∀ (t : Nat) (ht : t ≤ ex.acts.length) (w u : Node),
      0 < nodeVC ex ⟨t, Nat.lt_succ_of_le ht⟩ w u →
      ∃ (k : Fin ex.acts.length), k.1 < t ∧ owner G ex.acts[k.1] = u ∧
        eventVC ex k u = nodeVC ex ⟨t, Nat.lt_succ_of_le ht⟩ w u ∧
        ∃ (m : Fin ex.acts.length), m.1 < t ∧ owner G ex.acts[m.1] = w ∧
          (k = m ∨ HB G ex.acts k m) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht w u hPos
    cases t with
    | zero =>
      have h0 : nodeVC ex ⟨0, Nat.lt_succ_of_le ht⟩ w = vcZero := (ex.init (.inl w)).2
      rw [h0] at hPos
      exact absurd hPos (Nat.lt_irrefl 0)
    | succ t =>
      have htLt : t < ex.acts.length := Nat.lt_of_succ_le ht
      let idx : Fin ex.acts.length := ⟨t, htLt⟩
      by_cases hw : w = owner G ex.acts[idx.1]
      · by_cases hu : u = w
        · subst hu
          exact ⟨idx, Nat.lt_succ_self t, hw.symm, by unfold eventVC; rw [← hw],
            idx, Nat.lt_succ_self t, hw.symm, Or.inl rfl⟩
        · have hO := vc_step_owner ex idx
          dsimp only [idx] at hO hw
          cases hA : ex.acts[t] with
          | receive e mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hO hw
            have hVal : nodeVC ex ⟨t + 1, Nat.lt_succ_of_le ht⟩ w u =
                max (nodeVC ex ⟨t, Nat.lt_succ_of_lt htLt⟩ w u) (tag u) := by
              rw [hw, hO, ← hw]; simp [vcInc, vcMax, hu]
            rw [hVal] at hPos ⊢
            rcases le_total (nodeVC ex ⟨t, Nat.lt_succ_of_lt htLt⟩ w u) (tag u) with hLe | hLe
            · rw [max_eq_right hLe] at hPos ⊢
              obtain ⟨s, hsLt, hSendS, _, hHBst⟩ := ex.fifo_matching_send (j := idx) hA
              have hOS := vc_step_owner ex s
              rw [hSendS] at hOS
              have hTagEq : tag = nodeVC ex ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ (owner G ex.acts[s.1]) := by
                rw [hOS.2, hSendS]
              rw [hTagEq] at hPos ⊢
              obtain ⟨k, hkLt, hOwnK, hEvK, m0, hm0Lt, hOwnM0, hKM0⟩ :=
                ih (s.1 + 1) (Nat.succ_lt_succ hsLt) (Nat.succ_le_of_lt s.2) (owner G ex.acts[s.1]) u hPos
              have hHBks : k = s ∨ HB G ex.acts k s := by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm0Lt) with hmLtS | hmEqS
                · have hMS : HBStep G ex.acts m0 s := Or.inl ⟨hmLtS, hOwnM0⟩
                  rcases hKM0 with rfl | hKM
                  · exact Or.inr (Relation.TransGen.single hMS)
                  · exact Or.inr (Relation.TransGen.tail hKM hMS)
                · have hmEq : m0 = s := Fin.ext hmEqS
                  subst hmEq; exact hKM0
              have hHBkt : HB G ex.acts k idx := by
                rcases hHBks with rfl | hKS
                · exact Relation.TransGen.single hHBst
                · exact Relation.TransGen.tail hKS hHBst
              exact ⟨k, Nat.lt_trans hkLt (Nat.succ_lt_succ hsLt), hOwnK, hEvK,
                idx, Nat.lt_succ_self t, by dsimp only [idx]; rw [hA]; exact hw.symm, Or.inr hHBkt⟩
            · rw [max_eq_left hLe] at hPos ⊢
              obtain ⟨k, hkLt, hOwnK, hEvK, m0, hm0Lt, hOwnM0, hKM0⟩ :=
                ih t (Nat.lt_succ_self t) (Nat.le_of_lt htLt) w u hPos
              exact ⟨k, Nat.lt_succ_of_lt hkLt, hOwnK, hEvK, m0, Nat.lt_succ_of_lt hm0Lt, hOwnM0, hKM0⟩
          | send e mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hO hw
            have hVal : nodeVC ex ⟨t + 1, Nat.lt_succ_of_le ht⟩ w u =
                nodeVC ex ⟨t, Nat.lt_succ_of_lt htLt⟩ w u := by
              rw [hw, hO.1, ← hw]; simp [vcInc, hu]
            rw [hVal] at hPos ⊢
            obtain ⟨k, hkLt, hOwnK, hEvK, m0, hm0Lt, hOwnM0, hKM0⟩ :=
              ih t (Nat.lt_succ_self t) (Nat.le_of_lt htLt) w u hPos
            exact ⟨k, Nat.lt_succ_of_lt hkLt, hOwnK, hEvK, m0, Nat.lt_succ_of_lt hm0Lt, hOwnM0, hKM0⟩
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            rw [hA] at hO hw
            have hVal : nodeVC ex ⟨t + 1, Nat.lt_succ_of_le ht⟩ w u =
                nodeVC ex ⟨t, Nat.lt_succ_of_lt htLt⟩ w u := by
              rw [hw, hO, ← hw]; simp [vcInc, hu]
            rw [hVal] at hPos ⊢
            obtain ⟨k, hkLt, hOwnK, hEvK, m0, hm0Lt, hOwnM0, hKM0⟩ :=
              ih t (Nat.lt_succ_self t) (Nat.le_of_lt htLt) w u hPos
            exact ⟨k, Nat.lt_succ_of_lt hkLt, hOwnK, hEvK, m0, Nat.lt_succ_of_lt hm0Lt, hOwnM0, hKM0⟩
      · have hEq := vc_step_other ex idx hw
        rw [hEq] at hPos ⊢
        obtain ⟨k, hkLt, hOwnK, hEvK, m0, hm0Lt, hOwnM0, hKM0⟩ :=
          ih t (Nat.lt_succ_self t) (Nat.le_of_lt htLt) w u hPos
        exact ⟨k, Nat.lt_succ_of_lt hkLt, hOwnK, hEvK, m0, Nat.lt_succ_of_lt hm0Lt, hOwnM0, hKM0⟩

/-- Helper: `eventVC ex i (owner i) ≤ eventVC ex j (owner i)` and `i ≠ j` implies `HB G ex.acts i j`. -/
private lemma vc_coord_le_imp_hb {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) {i j : Fin ex.acts.length}
    (hne : i ≠ j)
    (hLeU : eventVC ex i (owner G ex.acts[i.1]) ≤ eventVC ex j (owner G ex.acts[i.1])) :
    HB G ex.acts i j := by
  let u := owner G ex.acts[i.1]
  let w := owner G ex.acts[j.1]
  have hPosJ : 0 < nodeVC ex ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ w u :=
    Nat.lt_of_lt_of_le (eventVC_self_pos ex i) hLeU
  obtain ⟨k, _, hOwnK, hEvK, m, hmLt, hOwnM, hKM⟩ :=
    vc_entry_witness ex (j.1 + 1) (Nat.succ_le_of_lt j.2) w u hPosJ
  have hiLeK : i.1 ≤ k.1 := by
    by_contra hGt
    have hKltI : k.1 < i.1 := Nat.lt_of_not_ge hGt
    have hMono := vector_clock_monotone ex u (t1 := ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
      (t2 := ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (Nat.succ_le_of_lt hKltI) u
    have hInc := eventVC_self_strict_inc ex i
    have hEvK' : eventVC ex k u = nodeVC ex ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u u := by
      unfold eventVC; rw [hOwnK]
    have hEvJ' : eventVC ex j u = nodeVC ex ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ w u := rfl
    dsimp only [u, w] at hMono hEvK' hEvJ' hEvK
    omega
  have hIM : i = m ∨ HB G ex.acts i m := by
    rcases Nat.lt_or_eq_of_le hiLeK with hIltK | hIeqK
    · have hIK : HBStep G ex.acts i k := Or.inl ⟨hIltK, hOwnK.symm⟩
      rcases hKM with rfl | hKM'
      · exact Or.inr (Relation.TransGen.single hIK)
      · exact Or.inr (Relation.TransGen.head hIK hKM')
    · have hEq : i = k := Fin.ext hIeqK
      subst hEq; exact hKM
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmLt) with hmLtJ | hmEqJ
  · have hMJ : HBStep G ex.acts m j := Or.inl ⟨hmLtJ, hOwnM⟩
    rcases hIM with rfl | hIM'
    · exact Relation.TransGen.single hMJ
    · exact Relation.TransGen.tail hIM' hMJ
  · have hEq : m = j := Fin.ext hmEqJ
    subst hEq
    rcases hIM with rfl | hIJ
    · exact absurd rfl hne
    · exact hIJ

/-- **Mattern–Fidge Exact Causality Theorem (Lynch §18.3)**:
In any execution of `vectorNetwork P`, event `i` happened before event `j` IF AND ONLY IF
`eventVC ex i < eventVC ex j` in the coordinatewise vector-clock order. -/
theorem vector_clock_lt_iff_hb {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i j : Fin ex.acts.length) :
    HB G ex.acts i j ↔ vcLt (eventVC ex i) (eventVC ex j) := by
  constructor
  · exact hb_imp_vcLt ex
  · intro hLt
    have hne : i ≠ j := fun h => by subst h; exact vcLt_irrefl _ hLt
    exact vc_coord_le_imp_hb ex hne (hLt.1 (owner G ex.acts[i.1]))

/-- **Concurrency Characterization**: two distinct events are concurrent (`¬ HB i j ∧ ¬ HB j i`)
if and only if their vector clocks are incomparable (`¬ vcLe (eventVC i) (eventVC j) ∧ ¬ vcLe (eventVC j) (eventVC i)`). -/
theorem vector_clock_concurrent_iff_incomparable {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) {i j : Fin ex.acts.length} (hne : i ≠ j) :
    (¬ HB G ex.acts i j ∧ ¬ HB G ex.acts j i) ↔
    (¬ vcLe (eventVC ex i) (eventVC ex j) ∧ ¬ vcLe (eventVC ex j) (eventVC ex i)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hLe => h1 (vc_coord_le_imp_hb ex hne (hLe _)),
           fun hLe => h2 (vc_coord_le_imp_hb ex hne.symm (hLe _))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hHB => h1 ((vector_clock_lt_iff_hb ex i j).mp hHB).1,
           fun hHB => h2 ((vector_clock_lt_iff_hb ex j i).mp hHB).1⟩

end Transformer

/-! ## §5. Charron-Bost (1991) Dimension `n` Lower Bound -/

/-- **Abstract Crown Dimension Lower Bound (Charron-Bost 1991)**:
Given `n ≥ 2` pairs `(e_i, f_i)` (`i : Fin n`) in any relation `R` satisfying:
1. `∀ i j, i ≠ j → R (e i) (f j)`,
2. `∀ i, ¬ R (e i) (f i)`,
3. `∀ i j, i ≠ j → ¬ R (e i) (e j)`,
no `k`-dimensional vector clock `C : α → (Fin k → Nat)` with `k < n` can satisfy
`∀ x y, R x y ↔ vcLt (C x) (C y)`. -/
theorem crown_dimension_lower_bound {α : Type} {n k : Nat} (hn : 2 ≤ n) (hk : k < n)
    (R : α → α → Prop) (e f : Fin n → α)
    (hCross : ∀ i j : Fin n, i ≠ j → R (e i) (f j))
    (hDiag : ∀ i : Fin n, ¬ R (e i) (f i))
    (hAntichain : ∀ i j : Fin n, i ≠ j → ¬ R (e i) (e j))
    (C : α → (Fin k → Nat))
    (hChar : ∀ x y : α, R x y ↔ vcLt (C x) (C y)) :
    False := by
  have hCoord : ∀ i : Fin n, ∃ c : Fin k, C (f i) c < C (e i) c := by
    intro i
    have hNotLt : ¬ vcLt (C (e i)) (C (f i)) := fun h => hDiag i ((hChar _ _).mpr h)
    have hNe : C (e i) ≠ C (f i) := by
      intro hEq
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hji : j ≠ i := by
        intro h
        have hVal : (i.1 + 1) % n = i.1 := congrArg Fin.val h
        by_cases hLast : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hLast] at hVal; omega
        · have : i.1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hVal; omega
      have hLt : vcLt (C (e j)) (C (f i)) := (hChar _ _).mp (hCross j i hji)
      rw [← hEq] at hLt
      exact hAntichain j i hji ((hChar _ _).mpr hLt)
    by_contra hAll
    push Not at hAll
    apply hNotLt
    refine ⟨hAll, ?_⟩
    by_contra hEqAll
    push Not at hEqAll
    exact hNe (vcLe_antisymm hAll hEqAll)
  choose coord hCoordLt using hCoord
  have hCard : Fintype.card (Fin k) < Fintype.card (Fin n) := by simp [hk]
  obtain ⟨i, j, hij, hEqC⟩ := Fintype.exists_ne_map_eq_of_card_lt coord hCard
  have h1 : C (e i) (coord i) ≤ C (f j) (coord i) := ((hChar _ _).mp (hCross i j hij)).1 (coord i)
  have h2 : C (e j) (coord i) ≤ C (f i) (coord i) := ((hChar _ _).mp (hCross j i hij.symm)).1 (coord i)
  have h3 : C (f i) (coord i) < C (e i) (coord i) := hCoordLt i
  have h4 : C (f j) (coord i) < C (e j) (coord i) := hEqC ▸ hCoordLt j
  omega

/-! ### Concrete `n`-Process Execution Realizing the `n`-Crown -/

/-- Complete directed topology on `Fin n` (for Charron-Bost realization). -/
def cbTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source e := e.1
  target e := e.2

/-- Stateless permissive endpoints on `cbTopo n` (allowing arbitrary local, send, and receive steps). -/
def cbProcess (n : Nat) (v : Fin n) :
    Automaton Unit (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) where
  role a := PointToPoint.role (cbTopo n) (.inl v) a
  initial _ := True
  initialized := ⟨(), trivial⟩
  step _ a _ := PointToPoint.role (cbTopo n) (.inl v) a ≠ .absent
  step_labeled := fun h => h
  input_enabled := fun _ _ h => ⟨(), by rw [h]; decide⟩

def cbEndpoints (n : Nat) :
    Endpoints (cbTopo n) (fun _ => Unit) Unit Unit Unit Unit where
  process v := cbProcess n v
  interface _ _ := rfl

/-- Cyclic shift `nextProc i = (i + 1) mod n` on `Fin n` (for `n ≥ 2`). -/
def nextProc {n : Nat} (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

private lemma nextProc_ne {n : Nat} (hn : 2 ≤ n) (i : Fin n) : nextProc hn i ≠ i := by
  intro h
  have hVal : (i.1 + 1) % n = i.1 := congrArg Fin.val h
  by_cases hLt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hLt] at hVal; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hVal; omega

private lemma nextProc_inj {n : Nat} (hn : 2 ≤ n) {i j : Fin n}
    (h : nextProc hn i = nextProc hn j) : i = j := by
  have hVal : (i.1 + 1) % n = (j.1 + 1) % n := congrArg Fin.val h
  by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hVal; exact Fin.ext (by omega)
  · have : j.1 + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at hVal; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj] at hVal; omega
  · exact Fin.ext (by omega)

/-- Ordered list of all directed edges `(src, dst)` with `dst ≠ src` and `dst ≠ nextProc src`. -/
def cbEdges {n : Nat} (hn : 2 ≤ n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun src => (List.finRange n).map fun dst => (src, dst)).filter
    fun e => decide (e.2 ≠ e.1 ∧ e.2 ≠ nextProc hn e.1)

private lemma cbEdges_mem {n : Nat} (hn : 2 ≤ n) (e : Fin n × Fin n) :
    e ∈ cbEdges hn ↔ e.2 ≠ e.1 ∧ e.2 ≠ nextProc hn e.1 := by
  simp [cbEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]

private lemma cbEdges_nodup {n : Nat} (hn : 2 ≤ n) : (cbEdges hn).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro src _
    exact (List.nodup_finRange n).map (fun _ _ h => congrArg Prod.snd h)
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro x ha hb
    simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
    rcases ha with ⟨d1, rfl⟩
    rcases hb with ⟨d2, hEq⟩
    exact hab (congrArg Prod.fst hEq).symm

/-- The 4-phase action list of the Charron-Bost `n`-crown execution:
- Phase 1 (`0 .. n-1`): `.internal i ()` (`e_i` on process `i`),
- Phase 2 (`n .. n+M-1`): `.send e ()` for each `e ∈ cbEdges hn`,
- Phase 3 (`n+M .. n+2M-1`): `.receive e ()` for each `e ∈ cbEdges hn`,
- Phase 4 (`n+2M .. 2n+2M-1`): `.internal (nextProc hn i) ()` (`f_i` on process `nextProc hn i`). -/
def cbActs {n : Nat} (hn : 2 ≤ n) : List (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) :=
  ((List.finRange n).map fun i => Action.internal i ()) ++
  ((cbEdges hn).map fun e => Action.send e ()) ++
  ((cbEdges hn).map fun e => Action.receive e ()) ++
  ((List.finRange n).map fun i => Action.internal (nextProc hn i) ())

/-- Wire state at step `t` of `cbActs`: edge `e` holds `[()]` iff its send has occurred (`< t`)
and its receive has not yet occurred (`≥ t`). -/
private def cbWireAt {n : Nat} (hn : 2 ≤ n) (t : Nat) (e : Fin n × Fin n) : List Unit :=
  List.replicate (sendRank e (cbActs hn) t - recvRank e (cbActs hn) t) ()

private def cbConfigAt {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ => Unit) Unit c := fun c =>
  match c with
  | .inl _ => ()
  | .inr e => cbWireAt hn t e

private lemma sendRank_succ {n : Nat} (hn : 2 ≤ n) (e : Fin n × Fin n) (i : Fin (cbActs hn).length) :
    sendRank e (cbActs hn) (i.1 + 1) =
      sendRank e (cbActs hn) i.1 +
        match (cbActs hn)[i.1] with | .send d _ => if d = e then 1 else 0 | _ => 0 := by
  unfold sendRank
  rw [List.take_succ_eq_append_getElem i.2, List.filter_append, List.length_append]
  cases (cbActs hn)[i.1] with
  | send d _ => by_cases h : d = e <;> simp [h]
  | _ => simp

private lemma recvRank_succ {n : Nat} (hn : 2 ≤ n) (e : Fin n × Fin n) (i : Fin (cbActs hn).length) :
    recvRank e (cbActs hn) (i.1 + 1) =
      recvRank e (cbActs hn) i.1 +
        match (cbActs hn)[i.1] with | .receive d _ => if d = e then 1 else 0 | _ => 0 := by
  unfold recvRank
  rw [List.take_succ_eq_append_getElem i.2, List.filter_append, List.length_append]
  cases (cbActs hn)[i.1] with
  | receive d _ => by_cases h : d = e <;> simp [h]
  | _ => simp

private lemma filter_map_send_len {n : Nat} (l : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    ((l.map fun d => (Action.send d () : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit)).filter
      fun a => match a with | .send e' _ => decide (e' = e) | _ => false).length = l.count e := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons, List.count_cons]
    by_cases h : hd = e
    · subst h; simp [ih]
    · simp [ih, h]

private lemma filter_map_recv_len {n : Nat} (l : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    ((l.map fun d => (Action.receive d () : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit)).filter
      fun a => match a with | .receive e' _ => decide (e' = e) | _ => false).length = l.count e := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.filter_cons, List.count_cons]
    by_cases h : hd = e
    · subst h; simp [ih]
    · simp [ih, h]

private lemma cbActs_send_lt {n : Nat} (hn : 2 ≤ n) {k : Nat} (hk : k < (cbActs hn).length)
    {e : Fin n × Fin n} (hSend : (cbActs hn)[k] = Action.send e ()) :
    n ≤ k ∧ k < n + (cbEdges hn).length := by
  constructor
  · by_contra hLt
    simp only [cbActs, List.append_assoc] at hSend
    rw [List.getElem_append_left (by simp; omega)] at hSend
    simp only [List.getElem_map] at hSend; cases hSend
  · by_contra hGe
    simp only [cbActs, List.append_assoc] at hSend
    rw [List.getElem_append_right (by simp; omega)] at hSend
    rw [List.getElem_append_right (by simp; omega)] at hSend
    by_cases h3 : k - n - (cbEdges hn).length < (cbEdges hn).length
    · rw [List.getElem_append_left (by simp [h3])] at hSend
      simp only [List.getElem_map] at hSend; cases hSend
    · rw [List.getElem_append_right (by simp; omega)] at hSend
      simp only [List.getElem_map] at hSend; cases hSend

private lemma cbActs_recv_bounds {n : Nat} (hn : 2 ≤ n) {k : Nat} (hk : k < (cbActs hn).length)
    {e : Fin n × Fin n} (hRecv : (cbActs hn)[k] = Action.receive e ()) :
    n + (cbEdges hn).length ≤ k ∧ k < n + 2 * (cbEdges hn).length := by
  constructor
  · by_contra hLt
    simp only [cbActs, List.append_assoc] at hRecv
    by_cases h1 : k < n
    · rw [List.getElem_append_left (by simp [h1])] at hRecv
      simp only [List.getElem_map] at hRecv; cases hRecv
    · rw [List.getElem_append_right (by simp; omega)] at hRecv
      rw [List.getElem_append_left (by simp; omega)] at hRecv
      simp only [List.getElem_map] at hRecv; cases hRecv
  · by_contra hGe
    simp only [cbActs, List.append_assoc] at hRecv
    rw [List.getElem_append_right (by simp; omega)] at hRecv
    rw [List.getElem_append_right (by simp; omega)] at hRecv
    rw [List.getElem_append_right (by simp; omega)] at hRecv
    simp only [List.getElem_map] at hRecv; cases hRecv

/-- Construct the concrete valid `FinExec (cbEndpoints n)` for `n ≥ 2`. -/
def cbExec {n : Nat} (hn : 2 ≤ n) : FinExec (cbEndpoints n) where
  acts := cbActs hn
  states t := cbConfigAt hn t.1
  init := by
    intro c
    cases c with
    | inl _ => trivial
    | inr e => simp [cbConfigAt, cbWireAt, sendRank, recvRank]; rfl
  step := by
    intro i
    have hRoleNe : familyRole (family (cbEndpoints n)) (cbActs hn)[i.1] ≠ .absent := by
      intro hAbs
      have hAll := (familyRole_absent_iff (A := family (cbEndpoints n)) (cbActs hn)[i.1]).mp hAbs
      cases hA : (cbActs hn)[i.1] with
      | invoke u _ => have := hAll (.inl u); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at this
      | respond u _ => have := hAll (.inl u); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control] at this
      | stop u => have := hAll (.inl u); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at this
      | internal u _ => have := hAll (.inl u); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control] at this
      | send e _ => have := hAll (.inr e); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at this
      | receive e _ => have := hAll (.inr e); rw [family_role, hA] at this; simp [PointToPoint.role, PointToPoint.control] at this
    refine ⟨hRoleNe, ?_⟩
    intro c
    cases c with
    | inl v =>
      by_cases hAbs : (family (cbEndpoints n) (.inl v)).role (cbActs hn)[i.1] = .absent
      · simp only [Participates, hAbs, ↓reduceIte]; rfl
      · simp only [Participates, hAbs, ↓reduceIte]
        simpa [family, cbEndpoints, cbProcess] using hAbs
    | inr e =>
      have hSR := sendRank_succ hn e i
      have hRR := recvRank_succ hn e i
      cases hA : (cbActs hn)[i.1] with
      | send d u =>
        cases u
        rw [hA] at hSR hRR
        by_cases hde : d = e
        · subst hde
          simp only [↓reduceIte] at hSR
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq]
          refine ⟨(.send, ()), rfl, ?_⟩
          show cbWireAt hn (i.1 + 1) d = cbWireAt hn i.1 d ++ [()]
          have hiLt := (cbActs_send_lt hn i.2 hA).2
          have hNoRecv : recvRank d (cbActs hn) i.1 = 0 := by
            unfold recvRank
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro a ha
            obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp ha
            have hjLen : j < i.1 := by rw [List.length_take] at hj; omega
            have hGet' : (cbActs hn)[j]'(Nat.lt_trans hjLen i.2) = a := by simpa [List.getElem_take] using hGet
            cases hActJ : a with
            | receive e' _ =>
              have hjGe := (cbActs_recv_bounds hn (Nat.lt_trans hjLen i.2) (hGet'.trans hActJ)).1
              omega
            | _ => simp
          simp only [cbWireAt, hSR, hRR, hNoRecv, Nat.add_zero, Nat.sub_zero, List.replicate_succ']
        · simp only [hde, ↓reduceIte, Nat.add_zero] at hSR hRR
          have hAbs : (family (cbEndpoints n) (.inr e)).role (.send d ()) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hde]
          simp only [Participates, hAbs, ↓reduceIte]
          show cbWireAt hn (i.1 + 1) e = cbWireAt hn i.1 e
          simp only [cbWireAt, hSR, hRR]
      | receive d u =>
        cases u
        rw [hA] at hSR hRR
        by_cases hde : d = e
        · subst hde
          simp only [↓reduceIte, Nat.add_zero] at hSR hRR
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq]
          refine ⟨(.receive, ()), rfl, rfl, ?_⟩
          show cbWireAt hn i.1 d = () :: cbWireAt hn (i.1 + 1) d
          have hiPhase3 := cbActs_recv_bounds hn i.2 hA
          let p1 : List (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) :=
            (List.finRange n).map fun i => Action.internal i ()
          let p2 : List (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) :=
            (cbEdges hn).map fun e => Action.send e ()
          let p3 : List (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) :=
            (cbEdges hn).map fun e => Action.receive e ()
          let p4 : List (Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit) :=
            (List.finRange n).map fun i => Action.internal (nextProc hn i) ()
          have hTakeEq : (cbActs hn).take i.1 =
              p1 ++ p2 ++ ((cbEdges hn).take (i.1 - (n + (cbEdges hn).length))).map (fun e => Action.receive e ()) := by
            have h1 : cbActs hn = (p1 ++ p2) ++ (p3 ++ p4) := by
              simp [cbActs, p1, p2, p3, p4, List.append_assoc]
            have hSub1 : (p1 ++ p2).length = n + (cbEdges hn).length := by simp [p1, p2]
            calc (cbActs hn).take i.1
                = ((p1 ++ p2) ++ (p3 ++ p4)).take i.1 := congrArg (List.take i.1) h1
              _ = (p1 ++ p2) ++ (p3 ++ p4).take (i.1 - (n + (cbEdges hn).length)) := by
                  rw [List.take_append, List.take_of_length_le (by rw [hSub1]; exact hiPhase3.1), hSub1]
              _ = p1 ++ p2 ++ ((cbEdges hn).take (i.1 - (n + (cbEdges hn).length))).map (fun e => Action.receive e ()) := by
                  rw [List.take_append_of_le_length (by simp [p3]; omega), ← List.map_take]
          have hDIdx : (cbEdges hn)[i.1 - (n + (cbEdges hn).length)]'(by omega) = d := by
            simp only [cbActs, List.append_assoc] at hA
            rw [List.getElem_append_right (by simp; omega)] at hA
            rw [List.getElem_append_right (by simp; omega)] at hA
            rw [List.getElem_append_left (by simp; omega)] at hA
            simp only [List.getElem_map] at hA
            injection hA with hEq
            convert hEq using 2
            simp only [List.length_map, List.length_finRange]; omega
          have hDMem : d ∈ cbEdges hn := hDIdx ▸ List.getElem_mem (by omega)
          have hSends1 : sendRank d (cbActs hn) i.1 = 1 := by
            unfold sendRank
            rw [hTakeEq, List.filter_append, List.filter_append, List.length_append, List.length_append]
            have hC1 : (List.filter (fun a => match a with | Action.send e' _ => decide (e' = d) | _ => false) p1).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; rintro _ h; rcases List.mem_map.mp h with ⟨_, _, rfl⟩; simp
            have hC3 : (List.filter (fun a : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit =>
                match a with | Action.send e' _ => decide (e' = d) | _ => false)
                (((cbEdges hn).take (i.1 - (n + (cbEdges hn).length))).map fun e => Action.receive e ())).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; rintro _ h; rcases List.mem_map.mp h with ⟨_, _, rfl⟩; simp
            have hC2 : (List.filter (fun a : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit =>
                match a with | Action.send e' _ => decide (e' = d) | _ => false) p2).length = 1 := by
              rw [filter_map_send_len, List.Nodup.count (cbEdges_nodup hn)]; simp [hDMem]
            have hSum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hC1 hC2) hC3
            convert hSum using 1
            congr 1
            · congr 1
              · congr 2; funext a; cases a <;> rfl
              · congr 2; funext a; cases a <;> rfl
            · congr 2; funext a; cases a <;> rfl
          have hRecvs0 : recvRank d (cbActs hn) i.1 = 0 := by
            unfold recvRank
            rw [hTakeEq, List.filter_append, List.filter_append, List.length_append, List.length_append]
            have hC1 : (List.filter (fun a : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit =>
                match a with | Action.receive e' _ => decide (e' = d) | _ => false) p1).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; rintro _ h; rcases List.mem_map.mp h with ⟨_, _, rfl⟩; simp
            have hC2 : (List.filter (fun a : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit =>
                match a with | Action.receive e' _ => decide (e' = d) | _ => false) p2).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; rintro _ h; rcases List.mem_map.mp h with ⟨_, _, rfl⟩; simp
            have hC3 : (List.filter (fun a : Action (Fin n) (Fin n × Fin n) Unit Unit Unit Unit =>
                match a with | Action.receive e' _ => decide (e' = d) | _ => false)
                (((cbEdges hn).take (i.1 - (n + (cbEdges hn).length))).map fun e => Action.receive e ())).length = 0 := by
              rw [filter_map_recv_len, List.count_eq_zero]
              intro hMem
              obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp hMem
              have hjLt : j < i.1 - (n + (cbEdges hn).length) := by rw [List.length_take] at hj; omega
              have hGet' : (cbEdges hn)[j]'(by omega) = d := by simpa [List.getElem_take] using hGet
              have hEqIdx := (List.Nodup.getElem_inj_iff (cbEdges_nodup hn)).mp (hGet'.trans hDIdx.symm)
              omega
            have hSum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hC1 hC2) hC3
            convert hSum using 1
            congr 1
            · congr 1
              · congr 2; funext a; cases a <;> rfl
              · congr 2; funext a; cases a <;> rfl
            · congr 2; funext a; cases a <;> rfl
          simp only [cbWireAt, hSR, hRR, hSends1, hRecvs0]
          rfl
        · simp only [hde, ↓reduceIte, Nat.add_zero] at hSR hRR
          have hAbs : (family (cbEndpoints n) (.inr e)).role (.receive d ()) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hde]
          simp only [Participates, hAbs, ↓reduceIte]
          show cbWireAt hn (i.1 + 1) e = cbWireAt hn i.1 e
          simp only [cbWireAt, hSR, hRR]
      | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
        rw [hA] at hSR hRR
        simp only [Nat.add_zero] at hSR hRR
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte]
        show cbWireAt hn (i.1 + 1) e = cbWireAt hn i.1 e
        simp only [cbWireAt, hSR, hRR]

private lemma cbActs_length {n : Nat} (hn : 2 ≤ n) :
    (cbActs hn).length = n + 2 * (cbEdges hn).length + n := by
  simp [cbActs]; omega

/-- Index of event `e_i` (Phase 1) in `cbExec hn`. -/
def cbEIdx {n : Nat} (hn : 2 ≤ n) (i : Fin n) : Fin (cbExec hn).acts.length :=
  ⟨i.1, by show i.1 < (cbActs hn).length; rw [cbActs_length]; omega⟩

/-- Index of event `f_i` (Phase 4) in `cbExec hn`. -/
def cbFIdx {n : Nat} (hn : 2 ≤ n) (i : Fin n) : Fin (cbExec hn).acts.length :=
  ⟨n + 2 * (cbEdges hn).length + i.1, by
    show n + 2 * (cbEdges hn).length + i.1 < (cbActs hn).length; rw [cbActs_length]; omega⟩

private lemma cbActs_get_e {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    (cbExec hn).acts[(cbEIdx hn i).1] = Action.internal i () := by
  show (cbActs hn)[i.1]'_ = Action.internal i ()
  simp only [cbActs, List.append_assoc]
  rw [List.getElem_append_left (by simp)]
  simp

private lemma cbActs_get_f {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    (cbExec hn).acts[(cbFIdx hn i).1] = Action.internal (nextProc hn i) () := by
  show (cbActs hn)[n + 2 * (cbEdges hn).length + i.1]'_ = Action.internal (nextProc hn i) ()
  simp only [cbActs, List.append_assoc]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_right (by simp; omega)]
  have hIdx : n + 2 * (cbEdges hn).length + i.1 - n - (cbEdges hn).length - (cbEdges hn).length = i.1 := by omega
  simp [hIdx]

/-- **Charron-Bost (1991) Vector Clock Dimension Lower Bound (Lynch §18.3)**:
For any `n ≥ 2` and any `k < n`, there exists a valid finite execution `ex` on `n` processes
(`cbEndpoints n` over `cbTopo n`) such that NO `k`-dimensional vector clock assignment
`C : Fin ex.acts.length → (Fin k → Nat)` characterizes the happened-before partial order `HB`. -/
theorem vector_clock_dimension_lower_bound {n k : Nat} (hn : 2 ≤ n) (hk : k < n) :
    ∃ ex : FinExec (cbEndpoints n),
      ¬ ∃ C : Fin ex.acts.length → (Fin k → Nat),
        ∀ i j : Fin ex.acts.length, HB (cbTopo n) ex.acts i j ↔ vcLt (C i) (C j) := by
  refine ⟨cbExec hn, ?_⟩
  rintro ⟨C, hChar⟩
  apply crown_dimension_lower_bound hn hk (HB (cbTopo n) (cbExec hn).acts)
    (cbEIdx hn) (cbFIdx hn) ?_ ?_ ?_ C hChar
  · -- Cross edges: `i ≠ j → HB (e_i) (f_j)`
    intro i j hij
    by_cases hEq : nextProc hn j = i
    · apply Relation.TransGen.single
      left
      refine ⟨by show i.1 < n + 2 * (cbEdges hn).length + j.1; omega, ?_⟩
      rw [cbActs_get_e, cbActs_get_f, hEq]
    · have hMem : (i, nextProc hn j) ∈ cbEdges hn := by
        rw [cbEdges_mem]
        exact ⟨hEq, fun h => hij (nextProc_inj hn h.symm)⟩
      obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hMem
      let sIdx : Fin (cbExec hn).acts.length := ⟨n + idx, by
        show n + idx < (cbActs hn).length; rw [cbActs_length]; omega⟩
      let rIdx : Fin (cbExec hn).acts.length := ⟨n + (cbEdges hn).length + idx, by
        show n + (cbEdges hn).length + idx < (cbActs hn).length; rw [cbActs_length]; omega⟩
      have hGetS : (cbExec hn).acts[sIdx.1] = Action.send (i, nextProc hn j) () := by
        show (cbActs hn)[n + idx]'_ = _
        simp only [cbActs, List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        rw [List.getElem_append_left (by simp [hIdxLt])]
        simp [hIdxEq]
      have hGetR : (cbExec hn).acts[rIdx.1] = Action.receive (i, nextProc hn j) () := by
        show (cbActs hn)[n + (cbEdges hn).length + idx]'_ = _
        simp only [cbActs, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        have hSub : n + (cbEdges hn).length + idx - n - (cbEdges hn).length = idx := by omega
        simp [hSub, hIdxEq]
      have h1 : HBStep (cbTopo n) (cbExec hn).acts (cbEIdx hn i) sIdx := by
        left; refine ⟨by show i.1 < n + idx; omega, ?_⟩
        rw [cbActs_get_e, hGetS]; rfl
      have h2 : HBStep (cbTopo n) (cbExec hn).acts sIdx rIdx := by
        right
        refine ⟨by show n + idx < n + (cbEdges hn).length + idx; omega,
          (i, nextProc hn j), (), (), hGetS, hGetR, ?_⟩
        have hS0 : sendRank (i, nextProc hn j) (cbExec hn).acts sIdx.1 = 0 := by
          unfold sendRank
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨q, hq, hqEq⟩ := List.mem_iff_getElem.mp ha
          have hqLt : q < n + idx := by rw [List.length_take] at hq; exact Nat.lt_of_lt_of_le hq (Nat.min_le_left _ _)
          have hqGet : (cbActs hn)[q]'(by rw [cbActs_length]; omega) = a := by
            rw [List.getElem_take] at hqEq; exact hqEq
          by_cases hqN : q < n
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_left (by simp [hqN])] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_right (by simp; omega)] at hqGet
            rw [List.getElem_append_left (by simp; omega)] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]
            have hNeE : (cbEdges hn)[q - n]'(by omega) ≠ (i, nextProc hn j) := by
              intro hEqE
              have hEqIdx := (List.Nodup.getElem_inj_iff (cbEdges_nodup hn)).mp (hEqE.trans hIdxEq.symm)
              omega
            simp [hNeE]
        have hR0 : recvRank (i, nextProc hn j) (cbExec hn).acts rIdx.1 = 0 := by
          unfold recvRank
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨q, hq, hqEq⟩ := List.mem_iff_getElem.mp ha
          have hqLt : q < n + (cbEdges hn).length + idx := by
            rw [List.length_take] at hq; exact Nat.lt_of_lt_of_le hq (Nat.min_le_left _ _)
          have hqGet : (cbActs hn)[q]'(by rw [cbActs_length]; omega) = a := by
            rw [List.getElem_take] at hqEq; exact hqEq
          by_cases hqN : q < n
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_left (by simp [hqN])] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
          · by_cases hqM : q < n + (cbEdges hn).length
            · simp only [cbActs, List.append_assoc] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_left (by simp; omega)] at hqGet
              simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
            · simp only [cbActs, List.append_assoc] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_left (by simp; omega)] at hqGet
              simp only [List.getElem_map] at hqGet; rw [← hqGet]
              have hNeE : (cbEdges hn)[q - n - (cbEdges hn).length]'(by omega) ≠ (i, nextProc hn j) := by
                intro hEqE
                have hEqIdx := (List.Nodup.getElem_inj_iff (cbEdges_nodup hn)).mp (hEqE.trans hIdxEq.symm)
                omega
              simp [hNeE]
        rw [hS0, hR0]
      have h3 : HBStep (cbTopo n) (cbExec hn).acts rIdx (cbFIdx hn j) := by
        left; refine ⟨by show n + (cbEdges hn).length + idx < n + 2 * (cbEdges hn).length + j.1; omega, ?_⟩
        rw [hGetR, cbActs_get_f]; rfl
      exact Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single h1) h2) h3
  · -- Diagonal non-reachability: `¬ HB (e_i) (f_i)` via `ReachFrom` invariant!
    intro i hHB
    let ReachFrom : Fin (cbExec hn).acts.length → Prop := fun x =>
      owner (cbTopo n) (cbExec hn).acts[x.1] = i ∨
      (n + (cbEdges hn).length ≤ x.1 ∧ owner (cbTopo n) (cbExec hn).acts[x.1] ≠ nextProc hn i)
    have hStepInv : ∀ x y, HBStep (cbTopo n) (cbExec hn).acts x y → ReachFrom x → ReachFrom y := by
      intro x y hStep hx
      rcases hStep with ⟨hlt, hOwn⟩ | ⟨_, e, _, _, hSend, hRecv, _⟩
      · rcases hx with hI | ⟨hGe, hNe⟩
        · left; rw [← hOwn]; exact hI
        · right; exact ⟨le_trans hGe (Nat.le_of_lt hlt), by rw [← hOwn]; exact hNe⟩
      · have hxB := cbActs_send_lt hn x.2 hSend
        have hyB := cbActs_recv_bounds hn y.2 hRecv
        have hOwnX : owner (cbTopo n) (cbExec hn).acts[x.1] = i := by
          rcases hx with hI | ⟨hGe, _⟩
          · exact hI
          · omega
        have hE1 : e.1 = i := by rw [hSend] at hOwnX; exact hOwnX
        have hEMem : e ∈ cbEdges hn := by
          change (cbActs hn)[x.1]'x.2 = Action.send e () at hSend
          simp only [cbActs, List.append_assoc] at hSend
          rw [List.getElem_append_right (by simp; omega)] at hSend
          rw [List.getElem_append_left (by simp; omega)] at hSend
          simp only [List.getElem_map] at hSend
          injection hSend with hEqE
          exact hEqE ▸ List.getElem_mem (by simp only [List.length_map, List.length_finRange]; have := hxB.1; have := hxB.2; omega)
        have hE2Ne : e.2 ≠ nextProc hn i := hE1 ▸ ((cbEdges_mem hn e).mp hEMem).2
        right
        refine ⟨hyB.1, ?_⟩
        rw [hRecv]; exact hE2Ne
    have hInv : ∀ x y, HB (cbTopo n) (cbExec hn).acts x y → ReachFrom x → ReachFrom y := by
      intro x y hXY
      induction hXY with
      | single hStep => exact hStepInv _ _ hStep
      | tail _ hStep ih => intro hx; exact hStepInv _ _ hStep (ih hx)
    have hStart : ReachFrom (cbEIdx hn i) := Or.inl (by rw [cbActs_get_e]; rfl)
    have hEnd := hInv _ _ hHB hStart
    rcases hEnd with hEq | ⟨_, hNe⟩
    · rw [cbActs_get_f] at hEq; exact nextProc_ne hn i hEq
    · rw [cbActs_get_f] at hNe; exact hNe rfl
  · -- Phase-1 antichain: `i ≠ j → ¬ HB (e_i) (e_j)`
    intro i j hij hHB
    have hSameOwn : ∀ x y, HB (cbTopo n) (cbExec hn).acts x y → y.1 < n →
        owner (cbTopo n) (cbExec hn).acts[x.1] = owner (cbTopo n) (cbExec hn).acts[y.1] := by
      intro x y hXY
      induction hXY with
      | single hStep =>
        intro hyLt
        rcases hStep with ⟨_, hOwn⟩ | ⟨_, e, _, u, _, hRecv, _⟩
        · exact hOwn
        · cases u; have hyB := cbActs_recv_bounds hn _ hRecv; omega
      | tail _ hStep ih =>
        intro hyLt
        rcases hStep with ⟨hlt, hOwn⟩ | ⟨_, e, _, u, _, hRecv, _⟩
        · exact (ih (Nat.lt_trans hlt hyLt)).trans hOwn
        · cases u; have hyB := cbActs_recv_bounds hn _ hRecv; omega
    have hEq := hSameOwn _ _ hHB j.2
    rw [cbActs_get_e, cbActs_get_e] at hEq
    exact hij hEq

end DistributedAlgorithms.LogicalTime.VectorClocks
