import DistributedAlgorithms.IOA.ExecutionPath
import Mathlib.Logic.Function.Basic

/-! Shared-memory step locality, Lynch, *Distributed Algorithms*, §§9.1–9.3,
printed pp. 239–244. Section 9.3 compares states. The step and finite-fragment
replay results below are consequences of the primitive rules. -/
namespace DistributedAlgorithms.SharedMemory.LocalReplay

open IOA

/-- Port directions are relative to the algorithm. -/
inductive Direction where
  | input | output

structure Signature (n : Nat) where
  Var : Type
  Value : Var → Type
  Proc : Fin n → Type
  User : Fin n → Type
  Port : Fin n → Direction → Type
  Local : Fin n → Type
  Access : Fin n → Var → Type
  Private : Fin n → Type

variable {n : Nat} {M : Signature n}

inductive Op (M : Signature n) (i : Fin n) where
  | port (d : Direction) (a : M.Port i d)
  | internal (a : M.Local i)
  | access (x : M.Var) (a : M.Access i x)
  | user (a : M.Private i)

abbrev Action (M : Signature n) := (i : Fin n) × Op M i
abbrev Heap (M : Signature n) := (x : M.Var) → M.Value x
abbrev Users (M : Signature n) := (i : Fin n) → M.User i

@[ext] structure SystemState (M : Signature n) where
  proc : (i : Fin n) → M.Proc i
  heap : Heap M

abbrev State (M : Signature n) := SystemState M × Users M

/-- Each primitive sees only its typed arguments. The totality clauses describe
receptive port endpoints and the existence of an outcome for each ready access. -/
structure Rules (M : Signature n) where
  procStart : (i : Fin n) → M.Proc i → Prop
  varStart : (x : M.Var) → M.Value x → Prop
  userStart : (i : Fin n) → M.User i → Prop
  procInit : ∀ i, ∃ p, procStart i p
  varInit : ∀ x, ∃ v, varStart x v
  userInit : ∀ i, ∃ u, userStart i u
  port : {i : Fin n} → {d : Direction} → M.Port i d → M.Proc i → M.Proc i → Prop
  localStep : {i : Fin n} → M.Local i → M.Proc i → M.Proc i → Prop
  ready : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → Prop
  outcome : {i : Fin n} → {x : M.Var} → M.Access i x →
    M.Proc i → M.Value x → M.Proc i → M.Value x → Prop
  accessTotal : ∀ {i x} (a : M.Access i x) p, ready a p →
    ∀ v, ∃ q w, outcome a p v q w
  userPort : {i : Fin n} → {d : Direction} → M.Port i d → M.User i → M.User i → Prop
  privateStep : {i : Fin n} → M.Private i → M.User i → M.User i → Prop
  procInput : ∀ {i} (a : M.Port i .input) p, ∃ q, port a p q
  userInput : ∀ {i} (a : M.Port i .output) u, ∃ v, userPort a u v

variable (R : Rules M)

/-- A memory access fixes every unnamed variable. A private user action
contributes an identity transition on the algorithm side of the product. -/
def procEffect (op : Op M i) (p : M.Proc i) (h : Heap M) (q : M.Proc i) (k : Heap M) : Prop :=
  match op with
  | .port _ a => R.port a p q ∧ k = h
  | .internal a => R.localStep a p q ∧ k = h
  | .access x a => R.ready a p ∧ R.outcome a p (h x) q (k x) ∧ ∀ y, y ≠ x → k y = h y
  | .user _ => q = p ∧ k = h

def userEffect (op : Op M i) (u v : M.User i) : Prop :=
  match op with
  | .port _ a => R.userPort a u v
  | .user a => R.privateStep a u v
  | .internal _ | .access .. => v = u

def systemRole (a : Action M) : Role :=
  match a.2 with
  | .port .input _ => .input
  | .port .output _ => .output
  | .internal _ | .access .. => .internal
  | .user _ => .absent

def usersRole (a : Action M) : Role :=
  match a.2 with
  | .port .input _ => .output
  | .port .output _ => .input
  | .internal _ | .access .. => .absent
  | .user _ => .internal

def systemEffect (s : SystemState M) (a : Action M) (t : SystemState M) : Prop :=
  procEffect R a.2 (s.proc a.1) s.heap (t.proc a.1) t.heap ∧
    ∀ j, j ≠ a.1 → t.proc j = s.proc j

def usersEffect (s : Users M) (a : Action M) (t : Users M) : Prop :=
  userEffect R a.2 (s a.1) (t a.1) ∧ ∀ j, j ≠ a.1 → t j = s j

def system : Automaton (SystemState M) (Action M) where
  role := systemRole
  initial s := (∀ i, R.procStart i (s.proc i)) ∧ ∀ x, R.varStart x (s.heap x)
  initialized := by
    obtain ⟨p, hp⟩ := Classical.skolem.mp R.procInit
    obtain ⟨h, hh⟩ := Classical.skolem.mp R.varInit
    exact ⟨⟨p,h⟩, hp, hh⟩
  step s a t := systemRole a ≠ .absent ∧ systemEffect R s a t
  step_labeled := fun h => h.1
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | input =>
        obtain ⟨q, hq⟩ := R.procInput a (s.proc i)
        exact ⟨⟨Function.update s.proc i q, s.heap⟩, by simp [systemRole],
          ⟨by simpa using hq, rfl⟩, fun _ hj => Function.update_of_ne hj ..⟩
      | output => cases h
    | _ => cases h

def users : Automaton (Users M) (Action M) where
  role := usersRole
  initial s := ∀ i, R.userStart i (s i)
  initialized := Classical.skolem.mp R.userInit
  step s a t := usersRole a ≠ .absent ∧ usersEffect R s a t
  step_labeled := fun h => h.1
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | output =>
        obtain ⟨v, hv⟩ := R.userInput a (s i)
        exact ⟨Function.update s i v, by simp [usersRole],
          by simpa [userEffect] using hv, fun _ hj => Function.update_of_ne hj ..⟩
      | input => cases h
    | _ => cases h

theorem compatible : Compatible (system R) (users R) := by
  rintro ⟨i, op⟩
  cases op with
  | port d a => cases d <;> simp [system, users, systemRole, usersRole]
  | _ => simp [system, users, systemRole, usersRole]

def closed := product (system R) (users R) (compatible R)

theorem initial_iff (s : State M) : (closed R).initial s ↔
    ((∀ i, R.procStart i (s.1.proc i)) ∧ ∀ x, R.varStart x (s.1.heap x)) ∧
    ∀ i, R.userStart i (s.2 i) := Iff.rfl

private theorem pi_eq {α : Type} {β : α → Type} {f g : (i : α) → β i} {i}
    (here : f i = g i) (away : ∀ j, j ≠ i → f j = g j) : f = g := by
  funext j
  by_cases h : j = i
  · exact h ▸ here
  · exact away j h

private theorem system_participates (s t : SystemState M) (a : Action M) :
    Participates (system R) s a t ↔ systemEffect R s a t := by
  unfold Participates
  change (if systemRole a = .absent then t = s else _ ∧ _) ↔ _
  split <;> rename_i h
  · obtain ⟨i, op⟩ := a
    cases op with
    | user b =>
      constructor
      · rintro rfl
        exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩
      · rintro ⟨⟨here, heap⟩, away⟩
        exact SystemState.ext (pi_eq here away) heap
    | port d b => cases d <;> cases h
    | _ => cases h
  · exact and_iff_right h

private theorem users_participate (s t : Users M) (a : Action M) :
    Participates (users R) s a t ↔ usersEffect R s a t := by
  unfold Participates
  change (if usersRole a = .absent then t = s else _ ∧ _) ↔ _
  split <;> rename_i h
  · obtain ⟨i, op⟩ := a
    cases op with
    | port d b => cases d <;> cases h
    | user b => cases h
    | _ =>
      exact ⟨fun e => e ▸ ⟨rfl, fun _ _ => rfl⟩, fun ⟨here, away⟩ => pi_eq here away⟩
  · exact and_iff_right h

/-- Expand the IOA product. Both port endpoints move, and any side absent
from the label has exactly its identity effect. -/
theorem closed_step_iff {s t : State M} {a : Action M} :
    (closed R).step s a t ↔ systemEffect R s.1 a t.1 ∧ usersEffect R s.2 a t.2 := by
  have present : combinedRole (systemRole a) (usersRole a) ≠ .absent := by
    obtain ⟨i, op⟩ := a
    cases op with
    | port d b => cases d <;> simp [combinedRole, systemRole, usersRole]
    | _ => simp [combinedRole, systemRole, usersRole]
  exact (and_iff_right present).trans (and_congr (system_participates ..) (users_participate ..))

variable {R}

theorem other_actor_frame {s t : State M} {a : Action M} (step : (closed R).step s a t)
    {j} (other : j ≠ a.1) : t.1.proc j = s.1.proc j ∧ t.2 j = s.2 j := by
  obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
  exact ⟨sys.2 j other, usr.2 j other⟩

def touched : Op M i → Option M.Var
  | .access x _ => some x
  | _ => none

theorem heap_frame {s t : State M} {i} {op : Op M i} (step : (closed R).step s ⟨i,op⟩ t)
    {y} (other : touched op ≠ some y) : t.1.heap y = s.1.heap y := by
  have effect := ((closed_step_iff R).mp step).1.1
  cases op with
  | access x a => exact effect.2.2 y (fun eq => other (congrArg some eq.symm))
  | _ => exact congrFun effect.2 y

theorem access_enabled_iff {s : State M} (a : M.Access i x) :
    (∃ t, (closed R).step s ⟨i,.access x a⟩ t) ↔ R.ready a (s.1.proc i) := by
  classical
  constructor
  · rintro ⟨t, st⟩
    exact ((closed_step_iff R).mp st).1.1.1
  · intro ready
    obtain ⟨q,w,out⟩ := R.accessTotal a _ ready (s.1.heap x)
    refine ⟨(⟨Function.update s.1.proc i q, Function.update s.1.heap x w⟩, s.2),
      (closed_step_iff R).mpr ⟨⟨⟨ready, ?_, ?_⟩, ?_⟩, rfl, fun _ _ => rfl⟩⟩
    · simpa using out
    · exact fun _ ne => Function.update_of_ne ne ..
    · exact fun _ ne => Function.update_of_ne ne ..

theorem private_system_stutters {s t : State M} (b : M.Private i)
    (step : (closed R).step s ⟨i,.user b⟩ t) : t.1 = s.1 := by
  have h := ((closed_step_iff R).mp step).1
  exact SystemState.ext (pi_eq h.1.1 h.2) h.1.2

theorem internal_users_stutter {s t : State M} {a : Action M}
    (internal : systemRole a = .internal) (step : (closed R).step s a t) : t.2 = s.2 := by
  obtain ⟨i, op⟩ := a
  have h := ((closed_step_iff R).mp step).2
  cases op with
  | port d b => cases d <;> cases internal
  | user b => cases internal
  | _ => exact pi_eq h.1 h.2

/-- A synchronized port needs a transition at each endpoint, both at its owner. -/
theorem port_enabled_iff {s : State M} (b : M.Port i d) :
    (∃ t, (closed R).step s ⟨i,.port d b⟩ t) ↔
      (∃ q, R.port b (s.1.proc i) q) ∧ ∃ v, R.userPort b (s.2 i) v := by
  constructor
  · rintro ⟨t, step⟩
    obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
    exact ⟨⟨_, sys.1.1⟩, _, usr.1⟩
  · rintro ⟨⟨q, hq⟩, v, hv⟩
    refine ⟨(⟨Function.update s.1.proc i q, s.1.heap⟩, Function.update s.2 i v),
      (closed_step_iff R).mpr ⟨⟨⟨?_, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
      ?_, fun _ ne => Function.update_of_ne ne ..⟩⟩
    · simpa using hq
    · simpa [userEffect] using hv

/-- The §9.3 state view includes the entire dependent tuple of shared values. -/
def view (i : Fin n) (s : State M) := (s.1.proc i, s.2 i, s.1.heap)

def Indistinguishable (i : Fin n) (s t : State M) := view i s = view i t

theorem replay_step {s t u : State M} {a : Action M}
    (same : Indistinguishable a.1 s u) (step : (closed R).step s a t) :
    ∃ v, (closed R).step u a v ∧ Indistinguishable a.1 t v := by
  obtain ⟨proc, user, heap⟩ : s.1.proc a.1 = u.1.proc a.1 ∧ s.2 a.1 = u.2 a.1 ∧
      s.1.heap = u.1.heap := by simpa [Indistinguishable, view] using same
  let v : State M := (⟨Function.update u.1.proc a.1 (t.1.proc a.1), t.1.heap⟩,
    Function.update u.2 a.1 (t.2 a.1))
  obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
  refine ⟨v, (closed_step_iff R).mpr ⟨⟨?_, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨?_, fun _ ne => Function.update_of_ne ne ..⟩⟩, ?_⟩
  · simpa [v, ← proc, ← heap] using sys.1
  · simpa [v, ← user] using usr.1
  · simp [Indistinguishable, view, v]

theorem enabled_iff_of_view {s u : State M} {a : Action M} (same : Indistinguishable a.1 s u) :
    (∃ t, (closed R).step s a t) ↔ ∃ v, (closed R).step u a v := by
  constructor <;> rintro ⟨_, st⟩
  · exact (replay_step same st).imp (fun _ h => h.1)
  · exact (replay_step (Eq.symm same) st).imp (fun _ h => h.1)

private theorem legal_cons_iff {S A : Type} {B : Automaton S A}
    {s t : S} {a : A} {xs : List (A × S)} :
    (Path.ofList s ((a,t)::xs)).Legal B ↔ B.step s a t ∧ (Path.ofList t xs).Legal B := by
  constructor
  · intro legal
    refine ⟨legal 0 a t rfl, fun k b v hit => ?_⟩
    rw [← Path.stateAt_cons s a t xs k]
    exact legal (k+1) b v hit
  · rintro ⟨step, tail⟩ k b v hit
    cases k with
    | zero => cases Option.some.inj hit; exact step
    | succ k => rw [Path.stateAt_cons]; exact tail k b v hit

/-- Equality of these lists aligns the full labels and the views immediately
after each event, including repeated labels and internal actions. -/
def viewedEvents (i : Fin n) (xs : List (Action M × State M)) :=
  xs.map fun (a,t) => (a, view i t)

/-- Replay this particular legal finite fragment, starting from any state
with the same view. The empty fragment also replays. -/
theorem replay_fragment {i : Fin n} {s u : State M} {xs : List (Action M × State M)}
    (same : Indistinguishable i s u) (legal : (Path.ofList s xs).Legal (closed R))
    (solo : ∀ e ∈ xs, e.1.1 = i) :
    ∃ ys, (Path.ofList u ys).Legal (closed R) ∧ viewedEvents i xs = viewedEvents i ys := by
  induction xs generalizing s u with
  | nil =>
    exact ⟨[], fun k _ _ hit => by simp [Path.ofList, Word.ofList] at hit, rfl⟩
  | cons e xs ih =>
    obtain ⟨a,t⟩ := e
    have owner := solo (a,t) (by simp)
    obtain ⟨step, tail⟩ := legal_cons_iff.mp legal
    obtain ⟨v, matchStep, next⟩ := replay_step (owner ▸ same) step
    obtain ⟨ys, matchTail, views⟩ := ih (owner ▸ next) tail (fun e he => solo e (by simp [he]))
    refine ⟨(a,v)::ys, legal_cons_iff.mpr ⟨matchStep, matchTail⟩, ?_⟩
    exact List.cons_eq_cons.mpr ⟨Prod.ext rfl (owner ▸ next), views⟩

end DistributedAlgorithms.SharedMemory.LocalReplay
