import DistributedAlgorithms.IOA.PointToPoint

/-!
# Chapter 17 — §17.2.1 Simulating Asynchronous Networks in Shared Memory (SWSR Bisimulation)

Formalizes the **Network → Shared Memory** direction of Lynch Chapter 17 (§17.2.1):
every asynchronous point-to-point FIFO network `PointToPoint.network P` over any directed
topology `G : Topology Node Edge` is **trace-equivalent (bisimilar)** — over both finite and
infinite executions — to a Single-Writer Single-Reader (SWSR) atomic read/write shared-memory
system `smAutomaton P`:

- Each directed edge `e : Edge` is represented by one SWSR atomic register `sentLog e : List M`
  (written exclusively by `G.source e` via append, read exclusively by `G.target e`).
- Each destination `G.target e` maintains a local read-cursor `delivered e : Nat` recording how
  many messages from `sentLog e` it has already consumed.
- The projection `projectToNet` maps each channel `e` to `(sentLog e).drop (delivered e)`,
  establishing an exact step-by-step correspondence preserving every action — including
  `invoke`, `respond`, and stopping failures (`stop i`).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.NetToSM

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint

section SWSRSimulation

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- Configuration of the SWSR shared-memory simulation of `PointToPoint.network P`:
- `proc i`: local state of process `i`.
- `sentLog e`: SWSR atomic register holding the append-only log of messages sent on edge `e`
  (written only by `G.source e`, read only by `G.target e`).
- `delivered e`: local cursor at `G.target e` counting messages already consumed from `sentLog e`. -/
structure SMConfig (G : Topology Node Edge) (State : Node → Type) (M : Type) where
  proc : (i : Node) → State i
  sentLog : Edge → List M
  delivered : Edge → Nat

/-- Projection from an SWSR shared-memory configuration to a `PointToPoint.network` configuration:
each FIFO channel `e` holds the unread suffix `(s.sentLog e).drop (s.delivered e)`. -/
def projectToNet (s : SMConfig G State M) : (c : Component Node Edge) → LocalState State M c
  | .inl i => s.proc i
  | .inr e => (s.sentLog e).drop (s.delivered e)

/-- SWSR channel transition relation on `(sentLog, delivered)`. -/
def smChannelStep (a : Action Node Edge M Input Output Local)
    (log log' : Edge → List M) (del del' : Edge → Nat) : Prop :=
  match a with
  | .send e m =>
      log' = Function.update log e (log e ++ [m]) ∧ del' = del
  | .receive e m =>
      log' = log ∧
      (log e)[del e]? = some m ∧
      del' = Function.update del e (del e + 1)
  | .invoke .. | .respond .. | .stop .. | .internal .. =>
      log' = log ∧ del' = del

/-- Map a `Word` elementwise while preserving `noHoles`. -/
def wordMap {α β : Type} (f : α → β) (w : Word α) : Word β where
  get? k := (w.get? k).map f
  noHoles := by
    intro i j hij hj
    have hj' : (w.get? j).isSome := by
      cases h : w.get? j <;> simp [h] at hj ⊢
    have hi' := w.noHoles hij hj'
    cases h : w.get? i <;> simp [h] at hi' ⊢

/-- The SWSR shared-memory automaton simulating `PointToPoint.network P`. -/
noncomputable def smAutomaton (P : Endpoints G State M Input Output Local) :
    Automaton (SMConfig G State M) (Action Node Edge M Input Output Local) where
  role a :=
    match a with
    | .invoke .. | .stop .. => .input
    | .respond .. | .send .. | .receive .. => .output
    | .internal .. => .internal
  initial s :=
    (∀ i, (P.process i).initial (s.proc i)) ∧
    (∀ e, s.sentLog e = []) ∧
    (∀ e, s.delivered e = 0)
  step s a s' :=
    (∀ i, Participates (P.process i) (s.proc i) a (s'.proc i)) ∧
    smChannelStep a s.sentLog s'.sentLog s.delivered s'.delivered
  initialized :=
    ⟨{ proc := fun i => (P.process i).initialized.choose
       sentLog := fun _ => []
       delivered := fun _ => 0 },
     ⟨fun i => (P.process i).initialized.choose_spec, fun _ => rfl, fun _ => rfl⟩⟩
  step_labeled := by
    intro s a s' _
    cases a <;> simp
  input_enabled := by
    intro s a ha
    cases a with
    | invoke i x =>
      have hRoleI : (P.process i).role (.invoke i x) = .input := by
        rw [P.interface]; simp [PointToPoint.role, PointToPoint.control, listener]
      let nextProc (j : Node) : State j :=
        if hj : j = i then
          hj ▸ ((P.process i).input_enabled (s.proc i) (.invoke i x) hRoleI).choose
        else s.proc j
      refine ⟨{ proc := nextProc, sentLog := s.sentLog, delivered := s.delivered }, ?_, rfl, rfl⟩
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Participates, hRoleI, reduceCtorEq, ↓reduceIte, nextProc]
        exact ((P.process j).input_enabled (s.proc j) (.invoke j x) hRoleI).choose_spec
      · have hAbs : (P.process j).role (.invoke i x) = .absent := by
          rw [P.interface]; simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hj]
        simp [Participates, hAbs, nextProc, hj]
    | stop i =>
      have hRoleI : (P.process i).role (.stop i) = .input := by
        rw [P.interface]; simp [PointToPoint.role, PointToPoint.control, listener]
      let nextProc (j : Node) : State j :=
        if hj : j = i then
          hj ▸ ((P.process i).input_enabled (s.proc i) (.stop i) hRoleI).choose
        else s.proc j
      refine ⟨{ proc := nextProc, sentLog := s.sentLog, delivered := s.delivered }, ?_, rfl, rfl⟩
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Participates, hRoleI, reduceCtorEq, ↓reduceIte, nextProc]
        exact ((P.process j).input_enabled (s.proc j) (.stop j) hRoleI).choose_spec
      · have hAbs : (P.process j).role (.stop i) = .absent := by
          rw [P.interface]; simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hj]
        simp [Participates, hAbs, nextProc, hj]
    | respond _ _ => simp at ha
    | internal _ _ => simp at ha
    | send _ _ => simp at ha
    | receive _ _ => simp at ha

/-- **SWSR Access Discipline**:
1. Only a `.send e m` action (controlled by `G.source e`) modifies register `sentLog e`.
2. Only a `.receive e m` action (listened to by `G.target e`) modifies cursor `delivered e`. -/
theorem sm_swsr_access_discipline (P : Endpoints G State M Input Output Local)
    {s s' : SMConfig G State M} {a : Action Node Edge M Input Output Local}
    (hStep : (smAutomaton P).step s a s') (e : Edge) :
    (s'.sentLog e ≠ s.sentLog e → ∃ m, a = .send e m ∧ PointToPoint.control G a = some (.inl (G.source e), .output)) ∧
    (s'.delivered e ≠ s.delivered e → ∃ m, a = .receive e m ∧ listener G a = some (.inl (G.target e))) := by
  obtain ⟨_, hCh⟩ := hStep
  cases a with
  | send d m =>
    obtain ⟨hLog, hDel⟩ := hCh
    refine ⟨fun hNe => ?_, fun hNe => absurd (congrFun hDel e) hNe⟩
    by_cases hEd : e = d
    · subst hEd; exact ⟨m, rfl, rfl⟩
    · rw [hLog, Function.update_of_ne hEd] at hNe; exact absurd rfl hNe
  | receive d m =>
    obtain ⟨hLog, _, hDel⟩ := hCh
    refine ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => ?_⟩
    by_cases hEd : e = d
    · subst hEd; exact ⟨m, rfl, rfl⟩
    · rw [hDel, Function.update_of_ne hEd] at hNe; exact absurd rfl hNe
  | invoke _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | respond _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | stop _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | internal _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩

private lemma list_drop_append_singleton_of_le {α : Type} {l : List α} {k : Nat} (h : k ≤ l.length) (x : α) :
    (l ++ [x]).drop k = l.drop k ++ [x] :=
  List.drop_append_of_le_length h

private lemma list_drop_eq_cons_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α}
    (h : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  have hk : k < l.length := by
    by_contra hGe
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at h
    cases h
  have hVal : l[k] = x := by
    rw [List.getElem?_eq_getElem hk] at h
    exact Option.some.inj h
  rw [← hVal]
  exact List.drop_eq_getElem_cons hk

/-- Invariant: in every reachable configuration of `smAutomaton P`, every read cursor satisfies
`delivered e ≤ (sentLog e).length`. -/
lemma sm_cursor_le_log (P : Endpoints G State M Input Output Local)
    {r : Path (SMConfig G State M) (Action Node Edge M Input Output Local)}
    (hExec : r.IsExecution (smAutomaton P)) :
    ∀ k e, (r.stateAt k).delivered e ≤ ((r.stateAt k).sentLog e).length := by
  intro k
  induction k with
  | zero =>
    intro e
    change r.start.delivered e ≤ (r.start.sentLog e).length
    rw [hExec.1.2.1 e, hExec.1.2.2 e]
    exact le_rfl
  | succ k ih =>
    intro e
    cases hEv : r.events.get? k with
    | none =>
      simp only [Path.stateAt, hEv]
      exact ih e
    | some pair =>
      rcases pair with ⟨a, s'⟩
      have hStep := hExec.2 k a s' hEv
      simp only [Path.stateAt, hEv]
      obtain ⟨_, hCh⟩ := hStep
      cases a with
      | send d m =>
        obtain ⟨hLog, hDel⟩ := hCh
        rw [hLog, hDel]
        by_cases hEd : e = d
        · subst hEd; simp only [Function.update_self, List.length_append, List.length_singleton]
          exact Nat.le_succ_of_le (ih e)
        · rw [Function.update_of_ne hEd]; exact ih e
      | receive d m =>
        obtain ⟨hLog, hGet, hDel⟩ := hCh
        rw [hLog, hDel]
        by_cases hEd : e = d
        · subst hEd; simp only [Function.update_self]
          have hLt : (r.stateAt k).delivered e < ((r.stateAt k).sentLog e).length := by
            by_contra hGe
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hGet
            cases hGet
          exact hLt
        · rw [Function.update_of_ne hEd]; exact ih e
      | invoke _ _ => obtain ⟨hLog, hDel⟩ := hCh; rw [hLog, hDel]; exact ih e
      | respond _ _ => obtain ⟨hLog, hDel⟩ := hCh; rw [hLog, hDel]; exact ih e
      | stop _ => obtain ⟨hLog, hDel⟩ := hCh; rw [hLog, hDel]; exact ih e
      | internal _ _ => obtain ⟨hLog, hDel⟩ := hCh; rw [hLog, hDel]; exact ih e

private lemma network_role_ne_absent (P : Endpoints G State M Input Output Local)
    (a : Action Node Edge M Input Output Local) :
    familyRole (family P) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family P) a).mp hAbs
  cases a with
  | invoke i x =>
    have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | respond i y =>
    have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this
  | stop i =>
    have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | internal i l =>
    have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this
  | send e m =>
    have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | receive e m =>
    have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this

/-- Single-step forward simulation: any valid `smAutomaton P` step from a configuration with
`delivered ≤ sentLog.length` projects via `projectToNet` to a valid `PointToPoint.network P` step. -/
lemma sm_to_net_step (P : Endpoints G State M Input Output Local)
    {s s' : SMConfig G State M} {a : Action Node Edge M Input Output Local}
    (hInv : ∀ e, s.delivered e ≤ (s.sentLog e).length)
    (hStep : (smAutomaton P).step s a s') :
    (PointToPoint.network P).step (projectToNet s) a (projectToNet s') := by
  obtain ⟨hProc, hCh⟩ := hStep
  refine ⟨network_role_ne_absent P a, ?_⟩
  intro c
  cases c with
  | inl i =>
    exact hProc i
  | inr e =>
    cases a with
    | send d m =>
      obtain ⟨hLog, hDel⟩ := hCh
      by_cases hEd : e = d
      · subst hEd
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, projectToNet, ↓reduceIte, reduceCtorEq]
        refine ⟨(.send, m), rfl, ?_⟩
        simp only [↓reduceIte]
        rw [hLog, hDel, Function.update_self, list_drop_append_singleton_of_le (hInv e)]
      · have hRole : (family P (.inr e)).role (.send d m) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hEd]
        simp only [Participates, hRole, ↓reduceIte, projectToNet]
        rw [hLog, hDel, Function.update_of_ne hEd]
    | receive d m =>
      obtain ⟨hLog, hGet, hDel⟩ := hCh
      by_cases hEd : e = d
      · subst hEd
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, projectToNet, ↓reduceIte, reduceCtorEq]
        refine ⟨(.receive, m), rfl, ?_⟩
        simp only [reduceCtorEq, ↓reduceIte, true_and]
        rw [hLog, hDel, Function.update_self]
        exact list_drop_eq_cons_of_getElem? hGet
      · have hRole : (family P (.inr e)).role (.receive d m) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hEd]
        simp only [Participates, hRole, ↓reduceIte, projectToNet]
        rw [hLog, hDel, Function.update_of_ne hEd]
    | invoke i x =>
      obtain ⟨hLog, hDel⟩ := hCh
      have hRole : (family P (.inr e)).role (.invoke i x) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port]
      simp only [Participates, hRole, ↓reduceIte, projectToNet, hLog, hDel]
      rfl
    | respond i y =>
      obtain ⟨hLog, hDel⟩ := hCh
      have hRole : (family P (.inr e)).role (.respond i y) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port]
      simp only [Participates, hRole, ↓reduceIte, projectToNet, hLog, hDel]
      rfl
    | stop i =>
      obtain ⟨hLog, hDel⟩ := hCh
      have hRole : (family P (.inr e)).role (.stop i) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port]
      simp only [Participates, hRole, ↓reduceIte, projectToNet, hLog, hDel]
      rfl
    | internal i l =>
      obtain ⟨hLog, hDel⟩ := hCh
      have hRole : (family P (.inr e)).role (.internal i l) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port]
      simp only [Participates, hRole, ↓reduceIte, projectToNet, hLog, hDel]
      rfl

/-- **Forward Execution Simulation (SWSR Shared Memory → Point-to-Point Network)**:
every (finite or infinite) execution `r` of `smAutomaton P` projects to a valid execution of
`PointToPoint.network P` with the exact same action word (preserving all external `invoke`,
`respond`, and `stop` events). -/
theorem sm_to_net_execution (P : Endpoints G State M Input Output Local)
    (r : Path (SMConfig G State M) (Action Node Edge M Input Output Local))
    (hExec : r.IsExecution (smAutomaton P)) :
    let rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local) :=
      { start := projectToNet r.start
        events := wordMap (fun p => (p.1, projectToNet p.2)) r.events }
    rNet.IsExecution (PointToPoint.network P) ∧
    wordMap Prod.fst rNet.events = wordMap Prod.fst r.events := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c
    cases c with
    | inl i => exact hExec.1.1 i
    | inr e =>
      simp only [projectToNet, family, fifo, LabeledFIFO.channel, SerialFIFO.channel]
      rw [hExec.1.2.1 e, hExec.1.2.2 e]; rfl
  · intro k a sNet' hEv
    simp only [wordMap] at hEv
    cases hOrig : r.events.get? k with
    | none => rw [hOrig] at hEv; cases hEv
    | some pair =>
      rcases pair with ⟨a0, s'⟩
      rw [hOrig] at hEv
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEv
      obtain ⟨hEqA, hEqS⟩ := hEv
      subst hEqA; subst hEqS
      have hStateEq : ∀ m,
          Path.stateAt { start := projectToNet r.start, events := wordMap (fun p => (p.1, projectToNet p.2)) r.events } m =
          projectToNet (r.stateAt m) := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [Path.stateAt, wordMap]
          cases r.events.get? m' with
          | none => exact ihm
          | some _ => rfl
      rw [hStateEq k]
      exact sm_to_net_step P (sm_cursor_le_log P hExec k) (hExec.2 k a0 s' hOrig)
  · ext k
    simp only [wordMap]
    cases r.events.get? k <;> rfl

/-- Cumulative send log along edge `e` after the first `k` steps of a network path `rNet`. -/
def sentLogAt (rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local)) :
    Nat → Edge → List M
  | 0, _ => []
  | k + 1, e =>
    match rNet.events.get? k with
    | some (.send d m, _) => if d = e then sentLogAt rNet k e ++ [m] else sentLogAt rNet k e
    | _ => sentLogAt rNet k e

/-- Cumulative receive count along edge `e` after the first `k` steps of a network path `rNet`. -/
def deliveredAt (rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local)) :
    Nat → Edge → Nat
  | 0, _ => 0
  | k + 1, e =>
    match rNet.events.get? k with
    | some (.receive d _, _) => if d = e then deliveredAt rNet k e + 1 else deliveredAt rNet k e
    | _ => deliveredAt rNet k e

/-- Lifted SWSR shared-memory state at step `k` of a network path `rNet`. -/
def liftState (rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local))
    (k : Nat) : SMConfig G State M where
  proc := fun i => rNet.stateAt k (.inl i)
  sentLog := sentLogAt rNet k
  delivered := deliveredAt rNet k

private lemma liftState_invariant (P : Endpoints G State M Input Output Local)
    (rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local))
    (hExec : rNet.IsExecution (PointToPoint.network P)) :
    ∀ k e,
      deliveredAt rNet k e ≤ (sentLogAt rNet k e).length ∧
      (sentLogAt rNet k e).drop (deliveredAt rNet k e) = rNet.stateAt k (.inr e) := by
  intro k
  induction k with
  | zero =>
    intro e
    have hInitE := hExec.1 (.inr e)
    simp only [family, fifo, LabeledFIFO.channel, SerialFIFO.channel] at hInitE
    exact ⟨le_rfl, by simp [sentLogAt, deliveredAt, Path.stateAt, hInitE]⟩
  | succ k ih =>
    intro e
    cases hEv : rNet.events.get? k with
    | none =>
      simp only [sentLogAt, deliveredAt, Path.stateAt, hEv]
      exact ih e
    | some pair =>
      rcases pair with ⟨a, sNet'⟩
      have hStep := (hExec.2 k a sNet' hEv).2 (.inr e)
      obtain ⟨hLe, hEq⟩ := ih e
      simp only [sentLogAt, deliveredAt, Path.stateAt, hEv]
      cases a with
      | send d m =>
        by_cases hEd : d = e
        · subst hEd
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
          rcases hStep with ⟨p, hp, hEqS⟩
          cases Option.some.inj hp
          simp only [↓reduceIte] at hEqS
          simp only [↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨Nat.le_succ_of_le hLe, ?_⟩
          rw [list_drop_append_singleton_of_le hLe, hEq, hEqS]
        · have hRole : (family P (.inr e)).role (.send d m) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hEd]
          simp only [Participates, hRole, ↓reduceIte] at hStep
          simp only [hEd, ↓reduceIte]
          exact ⟨hLe, hEq.trans hStep.symm⟩
      | receive d m =>
        by_cases hEd : d = e
        · subst hEd
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hStep
          rcases hStep with ⟨p, hp, hEqS⟩
          cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS
          rw [← hEq] at hEqS
          have hLt : deliveredAt rNet k d < (sentLogAt rNet k d).length := by
            by_contra hGe
            rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hGe)] at hEqS
            cases hEqS
          have hDrop := List.drop_eq_getElem_cons hLt
          rw [hEqS] at hDrop
          simp only [↓reduceIte]
          exact ⟨hLt, (List.cons.inj hDrop).2.symm⟩
        · have hRole : (family P (.inr e)).role (.receive d m) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hEd]
          simp only [Participates, hRole, ↓reduceIte] at hStep
          simp only [hEd, ↓reduceIte]
          exact ⟨hLe, hEq.trans hStep.symm⟩
      | invoke i x =>
        have hRole : (family P (.inr e)).role (.invoke i x) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port]
        simp only [Participates, hRole, ↓reduceIte] at hStep
        exact ⟨hLe, hEq.trans hStep.symm⟩
      | respond i y =>
        have hRole : (family P (.inr e)).role (.respond i y) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port]
        simp only [Participates, hRole, ↓reduceIte] at hStep
        exact ⟨hLe, hEq.trans hStep.symm⟩
      | stop i =>
        have hRole : (family P (.inr e)).role (.stop i) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port]
        simp only [Participates, hRole, ↓reduceIte] at hStep
        exact ⟨hLe, hEq.trans hStep.symm⟩
      | internal i l =>
        have hRole : (family P (.inr e)).role (.internal i l) = .absent := by
          simp [family, fifo, LabeledFIFO.channel, port]
        simp only [Participates, hRole, ↓reduceIte] at hStep
        exact ⟨hLe, hEq.trans hStep.symm⟩

/-- **Backward Execution Simulation (Point-to-Point Network → SWSR Shared Memory)**:
every (finite or infinite) execution `rNet` of `PointToPoint.network P` lifts to a valid execution
`rSM` of `smAutomaton P` with the exact same action word and matching projected states. -/
theorem net_to_sm_execution (P : Endpoints G State M Input Output Local)
    (rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local))
    (hExec : rNet.IsExecution (PointToPoint.network P)) :
    let rSM : Path (SMConfig G State M) (Action Node Edge M Input Output Local) :=
      { start := liftState rNet 0
        events :=
          { get? := fun k => (rNet.events.get? k).map (fun p => (p.1, liftState rNet (k + 1)))
            noHoles := by
              intro i j hij hj
              have hj' : (rNet.events.get? j).isSome := by
                cases h : rNet.events.get? j <;> simp [h] at hj ⊢
              have hi' := rNet.events.noHoles hij hj'
              cases h : rNet.events.get? i <;> simp [h] at hi' ⊢ } }
    rSM.IsExecution (smAutomaton P) ∧
    wordMap Prod.fst rSM.events = wordMap Prod.fst rNet.events ∧
    ∀ k, projectToNet (rSM.stateAt k) = rNet.stateAt k := by
  let rSM : Path (SMConfig G State M) (Action Node Edge M Input Output Local) :=
    { start := liftState rNet 0
      events :=
        { get? := fun k => (rNet.events.get? k).map (fun p => (p.1, liftState rNet (k + 1)))
          noHoles := by
            intro i j hij hj
            have hj' : (rNet.events.get? j).isSome := by
              cases h : rNet.events.get? j <;> simp [h] at hj ⊢
            have hi' := rNet.events.noHoles hij hj'
            cases h : rNet.events.get? i <;> simp [h] at hi' ⊢ } }
  have hStateLift : ∀ k, rSM.stateAt k = liftState rNet k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
      simp only [Path.stateAt, rSM]
      cases hEv : rNet.events.get? k' with
      | none =>
        rw [ih]
        simp only [liftState, Path.stateAt, sentLogAt, deliveredAt, hEv]
        rfl
      | some _ => rfl
  refine ⟨⟨⟨fun i => hExec.1 (.inl i), fun _ => rfl, fun _ => rfl⟩, ?_⟩, ?_, ?_⟩
  · intro k a s' hEv
    cases hOrig : rNet.events.get? k with
    | none => simp [hOrig] at hEv
    | some pair =>
      rcases pair with ⟨a0, sNet'⟩
      simp only [hOrig, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEv
      obtain ⟨hEqA, hEqS⟩ := hEv
      subst hEqA; subst hEqS
      rw [hStateLift k]
      have hStepNet := hExec.2 k a0 sNet' hOrig
      refine ⟨fun i => ?_, ?_⟩
      · have hI := hStepNet.2 (.inl i)
        have hPost : (liftState (G := G) rNet (k + 1)).proc i = sNet' (.inl i) := by
          simp [liftState, Path.stateAt, hOrig]; rfl
        rw [hPost]
        exact hI
      · cases a0 with
        | send d m =>
          refine ⟨?_, ?_⟩
          · funext e
            simp only [liftState, sentLogAt, hOrig]
            by_cases hEd : e = d
            · subst hEd; simp [Function.update_self]
            · simp [Ne.symm hEd, Function.update_of_ne hEd]
          · funext e; simp [liftState, deliveredAt, hOrig]
        | receive d m =>
          refine ⟨?_, ?_, ?_⟩
          · funext e; simp [liftState, sentLogAt, hOrig]
          · obtain ⟨_, hEq⟩ := liftState_invariant P rNet hExec k d
            have hD := hStepNet.2 (.inr d)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hD
            rcases hD with ⟨p, hp, hEqS⟩
            cases Option.some.inj hp
            simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS
            rw [← hEq] at hEqS
            have hLt : deliveredAt rNet k d < (sentLogAt rNet k d).length := by
              by_contra hGe
              rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hGe)] at hEqS
              cases hEqS
            have hDrop := List.drop_eq_getElem_cons hLt
            rw [hEqS] at hDrop
            have hHead : m = (sentLogAt rNet k d)[deliveredAt rNet k d] := (List.cons.inj hDrop).1
            simp only [liftState]
            rw [List.getElem?_eq_getElem hLt, hHead]
          · funext e
            simp only [liftState, deliveredAt, hOrig]
            by_cases hEd : e = d
            · subst hEd; simp [Function.update_self]
            · simp [Ne.symm hEd, Function.update_of_ne hEd]
        | invoke _ _ => exact ⟨by funext e; simp [liftState, sentLogAt, hOrig], by funext e; simp [liftState, deliveredAt, hOrig]⟩
        | respond _ _ => exact ⟨by funext e; simp [liftState, sentLogAt, hOrig], by funext e; simp [liftState, deliveredAt, hOrig]⟩
        | stop _ => exact ⟨by funext e; simp [liftState, sentLogAt, hOrig], by funext e; simp [liftState, deliveredAt, hOrig]⟩
        | internal _ _ => exact ⟨by funext e; simp [liftState, sentLogAt, hOrig], by funext e; simp [liftState, deliveredAt, hOrig]⟩
  · ext k
    simp only [wordMap]
    cases rNet.events.get? k <;> rfl
  · intro k
    rw [hStateLift k]
    funext c
    cases c with
    | inl i => rfl
    | inr e => exact (liftState_invariant P rNet hExec k e).2

/-- **Exact Trace Equivalence (Lynch §17.2.1)**:
a (finite or infinite) action word `trace` is the action sequence of an execution of
`PointToPoint.network P` if and only if it is the action sequence of an execution of the SWSR
shared-memory automaton `smAutomaton P` (preserving all external invocations, responses, and
stopping failures). -/
theorem net_sm_trace_equiv (P : Endpoints G State M Input Output Local)
    (trace : Word (Action Node Edge M Input Output Local)) :
    (∃ rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local),
      rNet.IsExecution (PointToPoint.network P) ∧ wordMap Prod.fst rNet.events = trace) ↔
    (∃ rSM : Path (SMConfig G State M) (Action Node Edge M Input Output Local),
      rSM.IsExecution (smAutomaton P) ∧ wordMap Prod.fst rSM.events = trace) := by
  constructor
  · rintro ⟨rNet, hEx, hTr⟩
    have ⟨hExSM, hTrSM, _⟩ := net_to_sm_execution P rNet hEx
    exact ⟨_, hExSM, hTrSM.trans hTr⟩
  · rintro ⟨rSM, hExSM, hTrSM⟩
    have ⟨hExNet, hTrNet⟩ := sm_to_net_execution P rSM hExSM
    exact ⟨_, hExNet, hTrNet.trans hTrSM⟩

end SWSRSimulation


end DistributedAlgorithms.SharedMemoryVsNetworks.NetToSM
