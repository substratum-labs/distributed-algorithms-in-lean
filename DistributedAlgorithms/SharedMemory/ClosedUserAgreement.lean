import DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

/-! Lynch, *Distributed Algorithms*, Example 9.2.1 (pp. 241–243) and Exercise 9.2.
The algorithm shares each visible event with the user at its named process. -/
namespace DistributedAlgorithms.SharedMemory.ClosedUserAgreement

open IOA
open AtomicFirstAgreement (Action)

inductive UserPhase where
  | request | wait | done
  deriving DecidableEq

structure User (V : Type) where
  phase : UserPhase
  decision : Option V
  error : Bool

variable {n : Nat} {V : Type}

def requesting : User V := ⟨.request, none, false⟩

def send (u : User V) : User V := if u.error then u else {u with phase := .wait}

def accept (u : User V) (v : V) : User V :=
  if u.error then u else if u.phase = .wait then ⟨.done, some v, false⟩
  else {u with error := true}

def target : Action n V → Fin n
  | .init i _ | .access i | .decide i _ | .dummy i => i

def userRole : Action n V → Role
  | .init .. => .output
  | .decide .. => .input
  | .dummy .. => .internal
  | .access .. => .absent

def userStep (u : User V) (a : Action n V) (t : User V) : Prop :=
  match a with
  | .init .. => (u.phase = .request ∨ u.error = true) ∧ t = send u
  | .decide _ v => t = accept u v
  | .dummy .. => u.error = true ∧ t = u
  | .access .. => False

def user (i : Fin n) : Automaton (User V) (Action n V) where
  role a := if i = target a then userRole a else .absent
  initial u := u = requesting
  step u a t := i = target a ∧ userStep u a t
  initialized := ⟨_, rfl⟩
  step_labeled := by
    rintro u a t ⟨eq, st⟩
    simp only [eq, ite_true]
    cases a <;> first | exact st.elim | intro e; cases e
  input_enabled := by
    intro u a h
    split at h
    · rename_i eq
      cases a <;> first | exact ⟨_, eq, rfl⟩ | cases h
    · cases h

def userTasks (i : Fin n) : TaskPartition (user (V := V) i) where
  Task := Unit
  member _ a := LocallyControlled (user i) a
  nonempty _ := ⟨.dummy i, Or.inr (by simp [user, target, userRole])⟩
  covers _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint _ _ := Subsingleton.elim ..

/-- A premature decision followed by dummy forever. All events after the
first belong to the same user task, although the user never supplies a value. -/
def errorRun (i : Fin n) (v : V) : Path (User V) (Action n V) :=
  let failed := accept requesting v
  ⟨requesting, Word.ofStream fun
    | 0 => (.decide i v, failed)
    | _+1 => (.dummy i, failed)⟩

theorem open_error_fair (i : Fin n) (v : V) :
    (errorRun i v).IsFairExecution (userTasks i) ∧
    (∀ k, ((errorRun i v).stateAt (k+1)).error = true) ∧
    (∀ k u t, (errorRun i v).events.get? k ≠ some (.init i u, t)) := by
  have failed k : (errorRun i v).stateAt (k+1) = accept requesting v := by cases k <;> rfl
  refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, fun k => by rw [failed]; rfl, ?_⟩
  · intro k a t hit
    cases k with
    | zero => cases hit; exact ⟨rfl, rfl⟩
    | succ k => cases hit; rw [failed]; exact ⟨rfl, rfl, rfl⟩
  · intro c
    left
    intro k
    exact ⟨k+1, Nat.le_succ k, .dummy i, _, rfl, Or.inr (by simp [user, target, userRole])⟩
  · intro k u t
    cases k <;> intro h <;> cases h

/-- The none coordinate is the entire atomic algorithm, including its shared register. -/
abbrev Coordinate (V : Type) : Option (Fin n) → Type
  | none => AtomicFirstAgreement.State n V
  | some _ => User V

def component : (c : Option (Fin n)) → Automaton (Coordinate V c) (Action n V)
  | none => AtomicFirstAgreement.system
  | some i => user i

def partition : (c : Option (Fin n)) → TaskPartition (component (V := V) c)
  | none => AtomicFirstAgreement.tasks
  | some i => userTasks i

theorem compatible : FamilyCompatible (component (n := n) (V := V)) where
  pairwise := by
    intro c d ne a
    cases c with
    | none =>
      cases d with
      | none => exact (ne rfl).elim
      | some j =>
        by_cases hit : j = target a <;> cases a <;>
          simp [component, AtomicFirstAgreement.system, user, hit, userRole]
    | some i =>
      cases d with
      | none =>
        by_cases hit : i = target a <;> cases a <;>
          simp [component, AtomicFirstAgreement.system, user, hit, userRole]
      | some j =>
        by_cases hi : i = target a <;> by_cases hj : j = target a
        · exact (ne (congrArg some (hi.trans hj.symm))).elim
        all_goals cases a <;> simp_all [component, user, userRole]
  finite_participation := by
    intro a
    refine ⟨(none :: (List.finRange n).map some).filter (fun c => signature (component c) a), ?_⟩
    intro c
    cases c <;> simp [signature]

abbrev State (n : Nat) (V : Type) := (c : Option (Fin n)) → Coordinate V c
noncomputable abbrev system := familyProduct (component (n := n) (V := V)) compatible
abbrev tasks := familyTaskPartition (compatible (n := n) (V := V)) partition
abbrev Run (n : Nat) (V : Type) := Path (State n V) (Action n V)

theorem closed_role (a : Action n V) : system.role a =
    match a with
    | .init .. | .decide .. => .output
    | .access .. | .dummy .. => .internal := by
  change familyRole component a = _
  cases a with
  | init i v =>
    simpa [component, user, target, userRole] using
      familyRole_of_participant component compatible (some i) (.init i v)
  | dummy i =>
    simpa [component, user, target, userRole] using
      familyRole_of_participant component compatible (some i) (.dummy i : Action n V)
  | access i => exact familyRole_of_participant component compatible none (.access i)
  | decide i v => exact familyRole_of_participant component compatible none (.decide i v)

open AtomicFirstAgreement (Local receive access finish nextPhase)

/-- The user learns its decision on the visible handoff, after the process has accessed the register. -/
def expected (l : Local V) : User V :=
  match l.phase with
  | .idle => requesting
  | .access | .decide => ⟨.wait, none, false⟩
  | .done => ⟨.done, l.output, false⟩

private theorem local_step {p q : AtomicFirstAgreement.State n V} {u z : User V}
    {a : Action n V} {i : Fin n}
    (alg : Participates AtomicFirstAgreement.system p a q)
    (usr : Participates (user i) u a z) (sync : u = expected (p.proc i)) :
    z = expected (q.proc i) ∧
      (z.phase = .request ↔ u.phase = .request ∧ ∀ v, a ≠ .init i v) := by
  subst u
  cases a with
  | dummy j =>
    change q = p at alg
    subst q
    by_cases same : i = j
    · subst j
      simp [Participates, user, target, userRole, userStep] at usr
      have err := usr.1
      cases hp : (p.proc i).phase <;> simp [expected, hp, requesting] at err
    · simp [Participates, user, target, same] at usr
      simp [usr]
  | init j v =>
    change AtomicFirstAgreement.Step p (.init j v) q at alg
    cases alg
    by_cases same : i = j
    · subst j
      simp [Participates, user, target, userRole, userStep] at usr
      cases hp : (p.proc i).phase <;>
        simp_all [expected, requesting, receive, nextPhase, send]
    · simp [Participates, user, target, same] at usr
      simp [usr, receive, Function.update_of_ne same, Ne.symm same]
  | access j =>
    change AtomicFirstAgreement.Step p (.access j) q at alg
    cases alg with
    | access _ ready =>
      have unchanged : z = expected (p.proc i) := by
        by_cases same : i = j <;> simpa [Participates, user, target, userRole, same] using usr
      by_cases same : i = j
      · subst j
        simp [unchanged, access, expected, ready]
      · simp [unchanged, access, Function.update_of_ne same]
  | decide j v =>
    change AtomicFirstAgreement.Step p (.decide j v) q at alg
    cases alg with
    | decide _ _ ready out =>
      by_cases same : i = j
      · subst j
        simp [Participates, user, target, userRole, userStep] at usr
        simp [usr, ready, out, finish, expected, accept]
      · simp [Participates, user, target, same] at usr
        simp [usr, finish, Function.update_of_ne same]

def Event (r : Run n V) (k : Nat) (a : Action n V) := ∃ s, r.events.get? k = some (a,s)

def NoInitBefore (r : Run n V) (k : Nat) (i : Fin n) :=
  ∀ j < k, ∀ v, ¬ Event r j (.init i v)

variable {r : Run n V}

private theorem noInit_succ (k : Nat) (i : Fin n) :
    NoInitBefore r (k+1) i ↔ NoInitBefore r k i ∧ ∀ v, ¬ Event r k (.init i v) := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨old, now⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact old j lt
    · exact now

/-- At every ordinary execution boundary the phase and decision agree with the
process, and request means that no earlier event supplied this user. -/
theorem reachable_sync (run : r.IsExecution system) (k : Nat) (i : Fin n) :
    r.stateAt k (some i) = expected ((r.stateAt k none).proc i) ∧
    ((r.stateAt k (some i)).phase = .request ↔ NoInitBefore r k i) := by
  induction k with
  | zero =>
    have alg : r.start none = AtomicFirstAgreement.start := run.1 none
    have usr : r.start (some i) = requesting := run.1 (some i)
    simp [Path.stateAt, alg, usr, expected, AtomicFirstAgreement.start, requesting, NoInitBefore]
  | succ k ih =>
    rw [noInit_succ]
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt, he, Event, ih.2] using ih.1
    | some e =>
      obtain ⟨a,t⟩ := e
      have st := run.2 k a t he
      have h := local_step (st.2 none) (st.2 (some i)) ih.1
      simpa [Path.stateAt, he, Event, ih.2, eq_comm] using h

theorem error_free (run : r.IsExecution system) (k : Nat) (i : Fin n) :
    (r.stateAt k (some i)).error = false := by
  rw [(reachable_sync run k i).1]
  cases h : ((r.stateAt k none).proc i).phase <;> simp [expected, h, requesting]

private theorem init_first (run : r.IsExecution system) {k i v}
    (e : Event r k (.init i v)) : NoInitBefore r k i := by
  obtain ⟨t, he⟩ := e
  have usr := (run.2 k _ t he).2 (some i)
  apply (reachable_sync run k i).2.mp
  simp [Participates, component, user, target, userRole, userStep, error_free run] at usr
  exact usr.1

theorem init_unique (run : r.IsExecution system) {k m i u v}
    (first : Event r k (.init i u)) (second : Event r m (.init i v)) : k = m :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => init_first run first m h v second)
    (Nat.le_of_not_gt fun h => init_first run second k h u first)

/-- Even a finite unfair prefix containing a decision contains its own earlier request. -/
theorem decision_order (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ j < k, ∃ u, Event r j (.init i u) := by
  classical
  by_contra! missing
  have req := (reachable_sync run k i).2.mpr missing
  obtain ⟨t, he⟩ := e
  have alg : AtomicFirstAgreement.Step _ _ _ := (run.2 k _ t he).2 none
  have ready : ((r.stateAt k none).proc i).phase = .decide := by
    generalize t none = q at alg
    cases alg
    assumption
  simp [(reachable_sync run k i).1, expected, ready] at req

theorem user_member {a : Action n V} {i : Fin n}
    (member : (userTasks i).member () a) : (∃ v, a = .init i v) ∨ a = .dummy i := by
  change LocallyControlled (user i) a at member
  by_cases eq : i = target a <;> cases a <;>
    simp_all [LocallyControlled, user, userRole, target]

theorem fair_supply [Nonempty V] (fair : r.IsFairExecution tasks) (i : Fin n) :
    ∃ k v, Event r k (.init i v) := by
  classical
  by_contra! missing
  rcases fair.2 ⟨some i, ()⟩ with acts | disabled
  · obtain ⟨k, _, a, t, he, member⟩ := acts 0
    rcases user_member member with ⟨v, rfl⟩ | rfl
    · exact missing k v ⟨t, he⟩
    · have usr := (fair.1.2 k _ t he).2 (some i)
      simp [Participates, component, user, userRole, target, userStep, error_free fair.1] at usr
  · obtain ⟨k, _, off⟩ := disabled 0
    have req := (reachable_sync fair.1 k i).2.mpr (fun j _ => missing j)
    apply off
    apply (family_task_enabled_iff compatible partition _ (some i) ()).2
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨.init i v, _, Or.inl (by simp [user, target, userRole]), rfl, Or.inl req, rfl⟩

noncomputable abbrev projected (r : Run n V) :=
  r.project (component none) (fun s => s none)

private theorem projected_event {k a} (present : signature (component none) a = true) :
    AtomicFirstAgreement.Event (projected r) k a ↔
      ∃ j, r.localCount (component none) j = k ∧ Event r j a := by
  constructor
  · rintro ⟨t, hit⟩
    obtain ⟨j, s, he, _, rank, _⟩ := (r.project_event_iff ..).1 hit
    exact ⟨j, rank, s, he⟩
  · rintro ⟨j, rfl, s, he⟩
    exact ⟨s none, (r.project_event_iff ..).2 ⟨j, s, he, present, rfl, rfl⟩⟩

theorem fair_response (fair : r.IsFairExecution tasks) {k i u} (input : Event r k (.init i u)) :
    ∃ m > k, ∃ v, Event r m (.decide i v) := by
  have localFair := family_fair_execution_projection compatible partition r fair none
  have hit := (projected_event (a := .init i u) rfl).2 ⟨k, rfl, input⟩
  obtain ⟨p, v, dec⟩ := AtomicFirstAgreement.input_has_decision localFair hit
  obtain ⟨m, _, he⟩ := (projected_event rfl).1 dec
  obtain ⟨j, jm, w, own⟩ := decision_order fair.1 he
  exact ⟨m, init_unique fair.1 own input ▸ jm, v, he⟩

/-- The algorithm participates in every visible closed event. Projection can
erase dummy events but preserves the entire external word, including its order. -/
theorem projected_word (r : Run n V) :
    (projected r).observable AtomicFirstAgreement.system = r.observable system := by
  change (r.project (component none) (fun s => s none)).observable (component none) = _
  rw [← family_observable_projection compatible r none]
  unfold Path.observable
  rw [Word.filter_filter]
  congr 1
  funext a
  cases a <;> simp [external, closed_role, signature, component, AtomicFirstAgreement.system]

private theorem visible_input {k i v} :
    (r.observable system).get? k = some (.init i v) ↔
    ∃ j, AtomicFirstAgreement.visibleCount (projected r) (r.localCount (component none) j) = k ∧
      Event r j (.init i v) := by
  rw [← projected_word, AtomicFirstAgreement.observable_iff rfl]
  constructor
  · rintro ⟨p, rank, e⟩
    obtain ⟨j, rfl, hit⟩ := (projected_event rfl).1 e
    exact ⟨j, rank, hit⟩
  · rintro ⟨j, rfl, hit⟩
    exact ⟨_, rfl, (projected_event rfl).2 ⟨j, rfl, hit⟩⟩

open AtomicFirstAgreement (InputAt DecisionAt TraceSafety)

theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) :
    TraceSafety w ∧ ∀ {i k m}, InputAt w i k → InputAt w i m → k = m := by
  obtain ⟨r, run, rfl⟩ := tr
  refine ⟨AtomicFirstAgreement.trace_safety
    ⟨_, family_execution_projection compatible r run none, projected_word r⟩, ?_⟩
  rintro i k m ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨j, rfl, e⟩ := visible_input.mp hu
  obtain ⟨l, rfl, f⟩ := visible_input.mp hv
  rw [init_unique run e f]

structure Outcome (w : Word (Action n V)) : Prop where
  exchange : ∀ i, ∃ k m, k < m ∧ InputAt w i k ∧ DecisionAt w i m ∧
    (∀ j, InputAt w i j → j = k) ∧ (∀ j, DecisionAt w i j → j = m)
  agreement : ∀ {k m i j u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  validity : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ j < k, ∃ p, w.get? j = some (.init p v)

theorem fair_trace_outcome [Nonempty V] {w : Word (Action n V)} (tr : IsFairTrace tasks w) :
    Outcome w := by
  obtain ⟨r, fair, rfl⟩ := tr
  obtain ⟨safe, only⟩ := trace_safety ⟨r, fair.1, rfl⟩
  refine ⟨?_, safe.agreement, safe.validity⟩
  intro i
  obtain ⟨j, v, e⟩ := fair_supply fair i
  have input : InputAt (r.observable system) i _ := ⟨v, visible_input.mpr ⟨j, rfl, e⟩⟩
  have trA : IsFairTrace AtomicFirstAgreement.tasks (r.observable system) :=
    ⟨_, family_fair_execution_projection compatible partition r fair none, projected_word r⟩
  obtain ⟨m, lt, d, hd⟩ := AtomicFirstAgreement.trace_first_input trA input
    (fun k hk earlier => (Nat.ne_of_lt hk) (only earlier input))
  exact ⟨_, m, lt, input, ⟨d, hd⟩, fun _ hj => only hj input, fun _ ⟨_, hj⟩ => safe.unique hj hd⟩

def interface : ExternalSignature (Action n V) where
  role
    | .init .. | .decide .. => .output
    | .access .. | .dummy .. => .absent
  noInternal a := by cases a <;> intro e <;> cases e

def Q : TraceProperty (Action n V) where
  sig := interface
  accepts w := w.Over interface.external ∧ Outcome w
  accepts_over := And.left

/-- Exercise 9.2. Every actual fair external word belongs to Q. -/
theorem fair_satisfies [Nonempty V] : (Q (n := n) (V := V)).FairSatisfies tasks := by
  have matched : (interface (n := n) (V := V)).Matches system := by
    constructor <;> intro a <;> cases a <;> simp [closed_role, interface]
  refine ⟨matched, fun w tr => ⟨?_, fair_trace_outcome tr⟩⟩
  obtain ⟨r, _, rfl⟩ := tr
  rw [matched.external_eq]
  exact r.actions.over_filter _

end DistributedAlgorithms.SharedMemory.ClosedUserAgreement
