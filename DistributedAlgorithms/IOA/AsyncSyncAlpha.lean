import DistributedAlgorithms.IOA.AsyncSyncSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# §16.4.1 Synchronizer Alpha ($\alpha$)

Implements Awerbuch's Synchronizer $\alpha$ as a real `PointToPoint.network` IOA over
`syncTopology edge`:
- `Input := Nat`: `invoke v r` delivers `safe(v, r)` from the §16.3 Safe Synchronizer front-end.
- `Output := Nat`: `respond v r` delivers `go(v, r)` back to the front-end.
- `Packet := Nat`: `safeMsg r` sent directly along every outgoing edge `(v, w)` once `safe(v, r)`
  is received.
- Once `v` has received `safeMsg r` from all in-neighbors `u` (`edge u v = true`), `v` emits
  `respond v r` (`go(v, r)`).

Proves:
1. **Unconditional Controller Soundness** (`alpha_sound`, no fairness, no `NoStops`):
   whenever `respond v r` occurs at step `k`, every in-neighbor `u` of `v` already has
   `selfSafe r = true` at step `k`.
2. **Exact `|E|` Sync Messages per Round** (`alpha_sends_le_rounds_mul_edges`,
   `alpha_sends_eq_at_round`): at most `R * |E|` sync messages across rounds `< R` (and `= R * |E|`
   when every edge has sent all rounds `< R`).
3. **Weak-Fairness Liveness** (`alpha_live`): whenever all in-neighbors `u` of `v` have
   `selfSafe r = true` at step `k`, `respond v r` eventually occurs.
4. **Parallel `O(ell + wireD)` Controller Latency** (`alpha_timed`): whenever all in-neighbors `u`
   of `v` have `selfSafe r = true` at step `k`, `respond v r` occurs by `time k + 2 * ell + wireD`.
-/

namespace DistributedAlgorithms.Synchronizers.Alpha

open IOA
open scoped BigOperators NNReal

/-- Actions of Synchronizer Alpha: `Input = Nat` (`safe`), `Output = Nat` (`go`), `Packet = Nat`. -/
abbrev Act {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  PointToPoint.Action (Fin n) (SyncEdge edge) Nat Nat Nat Empty

/-- Local state of node `v` in Synchronizer Alpha. -/
structure Local (n : Nat) where
  selfSafe : Nat → Bool
  sentSafe : Nat → Fin n → Bool
  nbSafe : Nat → Fin n → Bool
  goEmitted : Nat → Bool
  stopped : Bool

/-- Initial local state of node `v`. -/
def initialLocal (n : Nat) : Local n where
  selfSafe := fun _ => false
  sentSafe := fun _ _ => false
  nbSafe := fun _ _ => false
  goEmitted := fun _ => false
  stopped := false

/-- Local transition relation of node `v` in Synchronizer Alpha. -/
def localStep {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (st : Local n) (a : Act edge) (st' : Local n) : Prop :=
  match a with
  | .invoke j r =>
      j = v ∧ st' = { st with selfSafe := Function.update st.selfSafe r true }
  | .stop j =>
      j = v ∧ st' = { st with stopped := true }
  | .send e r =>
      e.1.1 = v ∧ st.stopped = false ∧ st.selfSafe r = true ∧ st.sentSafe r e.1.2 = false ∧
      st' = { st with sentSafe := fun r' w => if r' = r ∧ w = e.1.2 then true else st.sentSafe r' w }
  | .receive e r =>
      e.1.2 = v ∧
      st' = { st with nbSafe := fun r' u => if r' = r ∧ u = e.1.1 then true else st.nbSafe r' u }
  | .respond j r =>
      j = v ∧ st.stopped = false ∧ st.goEmitted r = false ∧
      (∀ u : Fin n, edge u v = true → st.nbSafe r u = true) ∧
      st' = { st with goEmitted := Function.update st.goEmitted r true }
  | .internal _ x => x.elim

/-- Process automaton for node `v` in Synchronizer Alpha. -/
def process {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) :
    Automaton (Local n) (Act edge) where
  role a := PointToPoint.role (syncTopology edge) (.inl v) a
  initial s := s = initialLocal n
  step := localStep edge v
  initialized := ⟨initialLocal n, rfl⟩
  step_labeled := by
    intro s a t h
    cases a with
    | invoke j r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | stop j => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, syncTopology]
    | receive e r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology]
    | respond j r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control]
    | internal _ x => exact x.elim
  input_enabled := by
    intro s a hRole
    cases a with
    | invoke j r =>
      have hEq : j = v := by
        by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq; exact ⟨_, rfl, rfl⟩
    | stop j =>
      have hEq : j = v := by
        by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hRole
      subst hEq; exact ⟨_, rfl, rfl⟩
    | receive e r =>
      have hEq : e.1.2 = v := by
        by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hRole
      subst hEq; exact ⟨_, rfl, rfl⟩
    | send e r =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hRole; split_ifs at hRole
    | respond j r =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hRole; split_ifs at hRole
    | internal _ x => exact x.elim

/-- Endpoints record for Synchronizer Alpha. -/
def endpoints {n : Nat} (edge : Fin n → Fin n → Bool) :
    PointToPoint.Endpoints (syncTopology edge) (fun _ => Local n) Nat Nat Nat Empty where
  process := process edge
  interface _ _ := rfl

/-- Global configuration of Synchronizer Alpha. -/
abbrev Config {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  (c : PointToPoint.Component (Fin n) (SyncEdge edge)) →
    PointToPoint.LocalState (fun _ : Fin n => Local n) Nat c

/-- Composed `PointToPoint` network automaton for Synchronizer Alpha. -/
noncomputable def network {n : Nat} (edge : Fin n → Fin n → Bool) :
    Automaton (Config edge) (Act edge) :=
  PointToPoint.network (endpoints edge)

/-- Node projection. -/
def node {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (v : Fin n) : Local n :=
  s (.inl v)

/-- Channel queue projection. -/
def transit {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (e : SyncEdge edge) : List Nat :=
  s (.inr e)

/-- Per-node locally controlled task index:
- `.inl (e, r)`: send `safeMsg r` on outgoing edge `e`
- `.inr r`: emit `respond v r` (`go(v, r)`) -/
abbrev NodeTask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) : Type :=
  ({ e : SyncEdge edge // e.1.1 = v } × Nat) ⊕ Nat

def taskOf {n : Nat} {edge : Fin n → Fin n → Bool} (v : Fin n) :
    Act edge → Option (NodeTask edge v)
  | .send e r => if h : e.1.1 = v then some (.inl (⟨e, h⟩, r)) else none
  | .respond j r => if j = v then some (.inr r) else none
  | _ => none

def processTasks {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) :
    TaskPartition (process edge v) where
  Task := NodeTask edge v
  member t a := taskOf v a = some t
  nonempty t := by
    rcases t with ⟨e, r⟩ | r
    · exact ⟨.send e.1 r, by simp [taskOf, e.2]⟩
    · exact ⟨.respond v r, by simp [taskOf]⟩
  covers a := by
    constructor
    · intro hLoc
      cases a with
      | invoke _ _ | stop _ =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | receive _ _ =>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hLoc
        split_ifs at hLoc <;> simp at hLoc
      | send e r =>
        have hSrc : e.1.1 = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hLoc
        exact ⟨.inl (⟨e, hSrc⟩, r), by simp [taskOf, hSrc]⟩
      | respond j r =>
        have hEq : j = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hLoc
        exact ⟨.inr r, by simp [taskOf, hEq]⟩
      | internal _ x => exact x.elim
    · rintro ⟨t, ht⟩
      cases a with
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at ht
      | send e r =>
        simp only [taskOf] at ht; split_ifs at ht with hSrc
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, syncTopology, hSrc]
      | respond j r =>
        simp only [taskOf] at ht; split_ifs at ht with hEq
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, hEq]
      | internal _ x => exact x.elim
  disjoint h1 h2 := Option.some.inj (h1.symm.trans h2)

noncomputable def tasks {n : Nat} (edge : Fin n → Fin n → Bool) :
    TaskPartition (network edge) :=
  PointToPoint.tasks (endpoints edge) (processTasks edge)

def NoStops {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Prop :=
  ∀ k j u, r.events.get? k ≠ some (.stop j, u)

/-- Total Alpha sync messages sent in `[0, k)`. -/
def syncSends {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    syncSends r k + match r.events.get? k with
      | some (.send _ _, _) => 1
      | _ => 0

section Proofs

variable {n : Nat} {edge : Fin n → Fin n → Bool} {r : Path (Config edge) (Act edge)}

private lemma step_node_other {s t : Config edge} {a : Act edge}
    (hStep : (network edge).step s a t) {v : Fin n}
    (hNot : PointToPoint.role (syncTopology edge) (.inl v) a = .absent) :
    node t v = node s v := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints edge) (.inl v)).role a = .absent := by
    rw [PointToPoint.family_role]; exact hNot
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_node_local {s t : Config edge} {a : Act edge}
    (hStep : (network edge).step s a t) {v : Fin n}
    (hAct : PointToPoint.role (syncTopology edge) (.inl v) a ≠ .absent) :
    localStep edge v (node s v) a (node t v) := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints edge) (.inl v)).role a ≠ .absent := by
    rw [PointToPoint.family_role]; exact hAct
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_transit_send_self {s t : Config edge} {e : SyncEdge edge} {m : Nat}
    (hStep : (network edge).step s (.send e m) t) :
    transit t e = transit s e ++ [m] := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_receive_self {s t : Config edge} {e : SyncEdge edge} {m : Nat}
    (hStep : (network edge).step s (.receive e m) t) :
    transit s e = m :: transit t e := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_other {s t : Config edge} {a : Act edge}
    (hStep : (network edge).step s a t) {e : SyncEdge edge}
    (hNe : ∀ m, a ≠ .send e m ∧ a ≠ .receive e m) :
    transit t e = transit s e := by
  have hPart := hStep.2 (.inr e)
  have hNone : PointToPoint.port e a = none := by
    cases a with
    | invoke _ _ | respond _ _ | stop _ => rfl
    | internal _ x => exact x.elim
    | send e' m => have hne : e' ≠ e := fun h => (hNe m).1 (by rw [h]); simp [PointToPoint.port, hne]
    | receive e' m => have hne : e' ≠ e := fun h => (hNe m).2 (by rw [h]); simp [PointToPoint.port, hne]
  have hAbs : (PointToPoint.fifo e : Automaton (List Nat) (Act edge)).role a = .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, hNone]
  unfold Participates at hPart
  simp only [PointToPoint.family, hAbs, ↓reduceIte] at hPart
  exact hPart

private lemma selfSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network edge).step s a t) (u : Fin n) (r' : Nat)
    (h : (node s u).selfSafe r' = true) : (node t u).selfSafe r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | send _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | invoke _ r0 =>
      rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

private lemma nbSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network edge).step s a t) (v u : Fin n) (r' : Nat)
    (h : (node s v).nbSafe r' u = true) : (node t v).nbSafe r' u = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | send _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ _ =>
      rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
      split_ifs
      · rfl
      · exact h

private lemma alpha_safety_inv (run : r.IsExecution (network edge)) (k : Nat) :
    (∀ (e : SyncEdge edge) (r' : Nat), r' ∈ transit (r.stateAt k) e → (node (r.stateAt k) e.1.1).selfSafe r' = true) ∧
    (∀ (v u : Fin n) (r' : Nat), (node (r.stateAt k) v).nbSafe r' u = true → (node (r.stateAt k) u).selfSafe r' = true) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro e r' hm; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hm; cases hm
    · intro v u r' h; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at h
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      rcases ih with ⟨hTr, hNb⟩
      refine ⟨?_, ?_⟩
      · intro e r' hm
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm
          exact selfSafe_preserved hStep e.1.1 r' (hTr e r' hm)
        | receive e' r0 =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact selfSafe_preserved hStep e.1.1 r' (hTr e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
            exact selfSafe_preserved hStep e.1.1 r' (hTr e r' hm)
        | send e' r0 =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact selfSafe_preserved hStep e.1.1 r' (hTr e r' hO)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1)
                (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, hSelf, _, _⟩
              exact selfSafe_preserved hStep e.1.1 r' hSelf
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
            exact selfSafe_preserved hStep e.1.1 r' (hTr e r' hm)
      · intro v w r' hN
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hN
          exact selfSafe_preserved hStep w r' (hNb v w r' hN)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hN; exact selfSafe_preserved hStep w r' (hNb v w r' hN)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hN; exact selfSafe_preserved hStep w r' (hNb v w r' hN)
          | send _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hN; exact selfSafe_preserved hStep w r' (hNb v w r' hN)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hN; exact selfSafe_preserved hStep w r' (hNb v w r' hN)
          | receive e' r0 =>
            rcases hLoc with ⟨_, hE⟩; rw [hE] at hN; dsimp only at hN
            split_ifs at hN with hM
            · rcases hM with ⟨rfl, rfl⟩
              have hPop := step_transit_receive_self hStep
              have hInTr : r' ∈ transit (r.stateAt k) e' := by rw [hPop]; exact List.mem_cons_self ..
              exact selfSafe_preserved hStep e'.1.1 r' (hTr e' r' hInTr)
            · exact selfSafe_preserved hStep w r' (hNb v w r' hN)

/-- **§16.4.1 Alpha Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Alpha emits `go(v, r')` (`respond v r'`) at step `k`, every in-neighbor `w` of `v`
already has `selfSafe r' = true` at step `k`. -/
theorem alpha_sound (run : r.IsExecution (network edge)) (k : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? k = some (.respond v r', u)) :
    ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 k (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hAllNb, _⟩
  intro w hE
  exact (alpha_safety_inv run k).2 v w r' (hAllNb w hE)

/-- **§16.4.1 Alpha Exact Sync Message Bound (`≤ R * |E|`)**:
if no node has sent `safeMsg r'` for `r' ≥ R` by step `k`, then `syncSends r k = ∑ e, ∑ r' < R, sentSafe`,
hence `syncSends r k ≤ R * |E|`. -/
theorem alpha_sends_le_rounds_mul_edges (run : r.IsExecution (network edge)) (k R : Nat)
    (hMaxR : ∀ t < k, ∀ e r' u, r.events.get? t = some (.send e r', u) → r' < R) :
    syncSends r k ≤ R * Fintype.card (SyncEdge edge) := by
  have hEq : ∀ t ≤ k,
      syncSends r t = ∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
        if (node (r.stateAt t) e.1.1).sentSafe r' e.1.2 then 1 else 0 := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends]; symm; apply Finset.sum_eq_zero; intro e _
      apply Finset.sum_eq_zero; intro r' _
      have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
      simp [h0, initialLocal]
    | succ t' ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      simp only [syncSends]
      cases hEv : r.events.get? t' with
      | none =>
        have hEqS : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
        rw [hEqS]; simp [ih']
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t' a u hEv
        rw [hPost]
        cases a with
        | internal _ x => exact x.elim
        | invoke j r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | stop j =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | receive e' r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.receive e' r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | respond j r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, _, _, _, hE⟩; rw [hE]
          simp [ih', hSEq]
        | send e0 r0 =>
          have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 r0 u hEv
          have hLoc0 := step_node_local hStep (v := e0.1.1)
            (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          rcases hLoc0 with ⟨_, _, _, hSF, hEq0⟩
          have hSumEq : (∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
                if (node u e.1.1).sentSafe r' e.1.2 then 1 else 0) =
              (∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
                if (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 then 1 else 0) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
            have hAt0 : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSafe r' e0.1.2 then 1 else 0) =
                (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSafe r' e0.1.2 then 1 else 0) + 1 := by
              have hMem : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
              rw [← Finset.add_sum_erase _ _ hMem, ← Finset.add_sum_erase _ _ hMem]
              have hAtR0 : (if (node u e0.1.1).sentSafe r0 e0.1.2 then 1 else 0) =
                  (if (node (r.stateAt t') e0.1.1).sentSafe r0 e0.1.2 then 1 else 0) + 1 := by
                rw [hEq0]; simp [hSF]
              have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                  (if (node u e0.1.1).sentSafe r' e0.1.2 then 1 else 0) =
                  (if (node (r.stateAt t') e0.1.1).sentSafe r' e0.1.2 then 1 else 0) := by
                intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hEq0]; simp [hne]
              rw [hAtR0, Finset.sum_congr rfl hRestR]; ring
            have hRestE : ∀ e ∈ Finset.univ.erase e0,
                (∑ r' ∈ Finset.range R, if (node u e.1.1).sentSafe r' e.1.2 then 1 else 0) =
                (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 then 1 else 0) := by
              intro e he
              have hne := (Finset.mem_erase.mp he).1
              apply Finset.sum_congr rfl; intro r' _
              by_cases hSrc : e.1.1 = e0.1.1
              · have hTgtNe : e.1.2 ≠ e0.1.2 := fun hT => hne (Subtype.ext (Prod.ext hSrc hT))
                rw [hSrc, hEq0]; simp [hTgtNe]
              · have hAbs : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.send e0 r0 : Act edge) = .absent := by
                  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hSrc]
                rw [step_node_other hStep hAbs]
            rw [hAt0, Finset.sum_congr rfl hRestE]; ring
          rw [ih', hSumEq]
  rw [hEq k le_rfl]
  calc ∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R, (if (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 then 1 else 0)
      ≤ ∑ _e : SyncEdge edge, ∑ _r' ∈ Finset.range R, 1 := by
          apply Finset.sum_le_sum; intro e _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
    _ = Fintype.card (SyncEdge edge) * R := by simp
    _ = R * Fintype.card (SyncEdge edge) := Nat.mul_comm _ _

private lemma alpha_running (run : r.IsExecution (network edge)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) : (node (r.stateAt k) v).stopped = false := by
  induction k with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k a u hEv
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | stop j => exact (noStops k j u hEv).elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih
        | send _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact ih
        | receive _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact ih

private lemma send_task_enabled (run : r.IsExecution (network edge)) (noStops : NoStops r)
    (k : Nat) (e : SyncEdge edge) (r' : Nat)
    (hSelf : (node (r.stateAt k) e.1.1).selfSafe r' = true)
    (hNotSent : (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 = false) :
    (tasks edge).Enabled ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints edge) (processTasks edge)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints edge)) family
    s (.inl e.1.1) (.inl (⟨e, rfl⟩, r'))).mpr ?_
  exact ⟨.send e r',
    { node s e.1.1 with sentSafe := fun r0 w => if r0 = r' ∧ w = e.1.2 then true else (node s e.1.1).sentSafe r0 w },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, alpha_running run noStops k e.1.1, hSelf, hNotSent, rfl⟩⟩

private lemma go_task_enabled (run : r.IsExecution (network edge)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hNotGo : (node (r.stateAt k) v).goEmitted r' = false)
    (hAll : ∀ u, edge u v = true → (node (r.stateAt k) v).nbSafe r' u = true) :
    (tasks edge).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints edge) (processTasks edge)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints edge)) family
    s (.inl v) (.inr r')).mpr ?_
  exact ⟨.respond v r',
    { node s v with goEmitted := Function.update (node s v).goEmitted r' true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, alpha_running run noStops k v, hNotGo, hAll, rfl⟩⟩

private lemma sentSafe_witness (run : r.IsExecution (network edge)) (k : Nat)
    (e : SyncEdge edge) (r' : Nat)
    (hSent : (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 = true) :
    ∃ j < k, ∃ u, r.events.get? j = some (.send e r', u) := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
    simp [h0, initialLocal] at hSent
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hSent; obtain ⟨j, hj, u, hJ⟩ := ih hSent
      exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost] at hSent
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) a = .absent
      · rw [step_node_other hStep hAct] at hSent
        obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hSent; obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hSent; obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hSent; obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hSent; obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | send e' r0 =>
          rcases hLoc with ⟨hSrc, _, _, _, hE⟩; rw [hE] at hSent; dsimp only at hSent
          split_ifs at hSent with hM
          · rcases hM with ⟨rfl, hTgt⟩
            have hEqE : e' = e := Subtype.ext (Prod.ext hSrc hTgt.symm)
            rw [hEqE] at hEv; exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
          · obtain ⟨j, hj, w, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma goEmitted_witness (run : r.IsExecution (network edge)) (k : Nat)
    (v : Fin n) (r' : Nat) (hGo : (node (r.stateAt k) v).goEmitted r' = true) :
    ∃ j < k, ∃ u, r.events.get? j = some (.respond v r', u) := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0
    simp [h0, initialLocal] at hGo
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hGo; obtain ⟨j, hj, u, hJ⟩ := ih hGo
      exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost] at hGo
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct] at hGo
        obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hGo; obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hGo; obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | send _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hGo; obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hGo; obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond j' r0 =>
          rcases hLoc with ⟨hJV, _, _, _, hE⟩; rw [hE] at hGo; dsimp only at hGo
          by_cases hr : r' = r0
          · subst hr; subst hJV; exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
          · simp [Function.update_of_ne hr] at hGo
            obtain ⟨j, hj, w, hJ⟩ := ih hGo; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

/-- **§16.4.1 Alpha Weak-Fairness Liveness**: whenever all in-neighbors `w` of `v` have
`selfSafe r' = true` at step `k`, Alpha eventually emits `respond v r'` (`go(v, r')`). -/
theorem alpha_live (fair : r.IsFairExecution (tasks edge)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) := by
  have hSelfMono : ∀ w t, k ≤ t → edge w v = true → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht hE
    induction t, ht using Nat.le_induction with
    | base => exact hAll w hE
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact selfSafe_preserved (fair.1.2 t' aT uT hEvT) w r' iht
  have hNbMono : ∀ w t1 t2, t1 ≤ t2 → (node (r.stateAt t1) v).nbSafe r' w = true →
      (node (r.stateAt t2) v).nbSafe r' w = true := by
    intro w t1 t2 h12 h
    induction t2, h12 using Nat.le_induction with
    | base => exact h
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact nbSafe_preserved (fair.1.2 t' aT uT hEvT) v w r' iht
  -- Step 1: every incoming edge `e = (w, v)` delivers `safeMsg r'` to `v`!
  let inEdge := { e : SyncEdge edge // e.1.2 = v }
  have hInDeliv : ∀ e : inEdge, ∃ k1, (node (r.stateAt k1) v).nbSafe r' e.1.1.1 = true := by
    intro ⟨e, hTgt⟩
    have hE : edge e.1.1 v = true := by rw [← hTgt]; exact e.2
    have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e r', uS) := by
      rcases fair.2 ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ with hOcc | hDis
      · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc k
        change taskOf e.1.1 aS = some (.inl (⟨e, rfl⟩, r')) at hMemS
        cases aS with
        | send eS rS =>
          simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
          have hP := Sum.inl.inj (Option.some.inj hMemS)
          have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
          have hEqR : rS = r' := (Prod.mk.inj hP).2
          subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
        | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
        | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
        | internal _ x => exact x.elim
      · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis k
        cases hS : (node (r.stateAt jD) e.1.1).sentSafe r' e.1.2 with
        | true => obtain ⟨jS, _, uS, hEvS⟩ := sentSafe_witness fair.1 jD e r' hS; exact ⟨jS, uS, hEvS⟩
        | false =>
          exact (hNotEnD (send_task_enabled fair.1 noStops jD e r' (hSelfMono e.1.1 jD hgeD hE) hS)).elim
    obtain ⟨jS, uS, hEvS⟩ := hSent
    obtain ⟨jR, _, uR, hEvR, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints edge) (processTasks edge) r e fair hEvS
    have hLocR := step_node_local (fair.1.2 jR (.receive e r') uR hEvR)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hTgt])
    rcases hLocR with ⟨_, hEqR⟩
    have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
    exact ⟨jR + 1, by rw [hPostR, hEqR]; simp⟩
  classical
  choose kIn hkIn using hInDeliv
  let kAll := Finset.univ.sup kIn
  have hAllNb : ∀ t, kAll ≤ t → ∀ w, edge w v = true → (node (r.stateAt t) v).nbSafe r' w = true := by
    intro t ht w hE
    let e : inEdge := ⟨⟨(w, v), hE⟩, rfl⟩
    exact hNbMono w (kIn e) t ((Finset.le_sup (Finset.mem_univ e)).trans ht) (hkIn e)
  -- Step 2: `respond v r'` fires!
  rcases fair.2 ⟨.inl v, .inr r'⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kAll
    change taskOf v a = some (.inr r') at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'
      have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMemJ)
      subst hEqR; exact ⟨j, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ _ => simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kAll
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true => obtain ⟨j, _, u, hEvJ⟩ := goEmitted_witness fair.1 jD v r' hG; exact ⟨j, u, hEvJ⟩
    | false => exact (hNotEnD (go_task_enabled fair.1 noStops jD v r' hG (hAllNb jD hgeD))).elim

/-- Wire delivery cap for Synchronizer Alpha. -/
def WireDeliveryCap (r : Path (Config edge) (Act edge)) (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ (e : SyncEdge edge) (j : Nat) (m : Nat) (u : Config edge),
    r.events.get? j = some (.send e m, u) →
    ∃ j' > j, ∃ v, r.events.get? j' = some (.receive e m, v) ∧
      time (j' + 1) ≤ time (j + 1) + wireD

/-- **§16.4.1 Alpha Parallel Elapsed-Time Bound (`T_ctrl = 2 * ell + wireD`)**:
whenever all in-neighbors `w` of `v` have `selfSafe r' = true` at step `k`, Alpha emits
`respond v r'` (`go(v, r')`) at some step `j` with `time (j + 1) ≤ time k + 2 * ell + wireD`. -/
theorem alpha_timed {bound : (tasks edge).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network edge)) (noStops : NoStops r)
    (clock : r.Admissible (tasks edge) bound time)
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ (e : SyncEdge edge) (r' : Nat), ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat), ∃ b, bound ⟨.inl v, .inr r'⟩ = some b ∧ b.val ≤ ell)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k + 2 * ell + wireD := by
  have hSelfMono : ∀ w t, k ≤ t → edge w v = true → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht hE
    induction t, ht using Nat.le_induction with
    | base => exact hAll w hE
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact selfSafe_preserved (run.2 t' aT uT hEvT) w r' iht
  have hNbMono : ∀ w t1 t2, t1 ≤ t2 → (node (r.stateAt t1) v).nbSafe r' w = true →
      (node (r.stateAt t2) v).nbSafe r' w = true := by
    intro w t1 t2 h12 h
    induction t2, h12 using Nat.le_induction with
    | base => exact h
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact nbSafe_preserved (run.2 t' aT uT hEvT) v w r' iht
  let inEdge := { e : SyncEdge edge // e.1.2 = v }
  have hInBy : ∀ e : inEdge, ∃ k1, (node (r.stateAt k1) v).nbSafe r' e.1.1.1 = true ∧
      time k1 ≤ time k + ell + wireD := by
    intro ⟨e, hTgt⟩
    have hE : edge e.1.1 v = true := by rw [← hTgt]; exact e.2
    have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e r', uS) ∧
        time (jS + 1) ≤ time k + ell := by
      cases hS : (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 with
      | true =>
        obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentSafe_witness run k e r' hS
        exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (le_add_of_nonneg_right zero_le)⟩
      | false =>
        obtain ⟨bS, hbSEq, hbSLe⟩ := sendCap e r'
        obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
          clock.wait ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ k bS hbSEq
            (send_task_enabled run noStops k e r' (hAll e.1.1 hE) hS)
        have hTimeEll : time (j + 1) ≤ time k + ell := hTimeJ.trans (add_le_add le_rfl hbSLe)
        rcases hOr with hMem | hDis
        · change taskOf e.1.1 a = some (.inl (⟨e, rfl⟩, r')) at hMem
          cases a with
          | send eS rS =>
            simp only [taskOf] at hMem; split_ifs at hMem with hSS
            have hP := Sum.inl.inj (Option.some.inj hMem)
            have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
            have hEqR : rS = r' := (Prod.mk.inj hP).2
            subst hEqE; subst hEqR; exact ⟨j, u, hEvJ, hTimeEll⟩
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
          | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
          | internal _ x => exact x.elim
        · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
          cases hS1 : (node (r.stateAt (j + 1)) e.1.1).sentSafe r' e.1.2 with
          | true =>
            obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentSafe_witness run (j + 1) e r' hS1
            exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
          | false =>
            have hEn1 := send_task_enabled run noStops (j + 1) e r' (hSelfMono e.1.1 (j + 1) (Nat.le_succ_of_le hge) hE) hS1
            exact (hDis (hPost ▸ hEn1)).elim
    obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
    obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS r' uS hEvS
    have hLocR := step_node_local (run.2 jR (.receive e r') uR hEvR)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hTgt])
    rcases hLocR with ⟨_, hEqR⟩
    have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
    exact ⟨jR + 1, by rw [hPostR, hEqR]; simp, hTimeR.trans (add_le_add hTimeS le_rfl)⟩
  classical
  choose kIn hkIn using hInBy
  let kAll := Finset.univ.sup kIn
  have hkAllT : time kAll ≤ time k + ell + wireD := by
    by_cases hEmp : (Finset.univ : Finset inEdge) = ∅
    · simp only [kAll, hEmp, Finset.sup_empty, bot_eq_zero]
      exact (clock.mono (Nat.zero_le k)).trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
    · obtain ⟨eMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
      rw [show kAll = kIn eMax from hMaxEq]; exact (hkIn eMax).2
  have hAllNb : ∀ t, kAll ≤ t → ∀ w, edge w v = true → (node (r.stateAt t) v).nbSafe r' w = true := by
    intro t ht w hE
    let e : inEdge := ⟨⟨(w, v), hE⟩, rfl⟩
    exact hNbMono w (kIn e) t ((Finset.le_sup (Finset.mem_univ e)).trans ht) (hkIn e).1
  cases hG : (node (r.stateAt kAll) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_witness run kAll v r' hG
    refine ⟨j, u, hEvJ, ?_⟩
    calc time (j + 1) ≤ time kAll := clock.mono hjLt
      _ ≤ time k + ell + wireD := hkAllT
      _ ≤ time k + 2 * ell + wireD := by
          have : time k + ell + wireD ≤ (time k + ell + wireD) + ell := le_add_of_nonneg_right zero_le
          convert this using 1; ring
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl v, .inr r'⟩ kAll bG hbGEq (go_task_enabled run noStops kAll v r' hG (hAllNb kAll le_rfl))
    have hTimeGoal : time (j + 1) ≤ time k + 2 * ell + wireD := by
      calc time (j + 1) ≤ time kAll + bG.val := hTimeJ
        _ ≤ (time k + ell + wireD) + ell := add_le_add hkAllT hbGLe
        _ = time k + 2 * ell + wireD := by ring
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr r') at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'
        have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMem)
        subst hEqR; exact ⟨j, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_witness run (j + 1) v r' hG1
        exact ⟨j0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        exact (hDis (hPost ▸ go_task_enabled run noStops (j + 1) v r' hG1 (hAllNb (j + 1) (Nat.le_succ_of_le hge)))).elim

end Proofs

end DistributedAlgorithms.Synchronizers.Alpha
