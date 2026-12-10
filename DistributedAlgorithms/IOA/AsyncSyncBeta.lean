import DistributedAlgorithms.IOA.AsyncSyncSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# §16.4.2 Synchronizer Beta ($\beta$)

Implements Awerbuch's Synchronizer $\beta$ as a real `PointToPoint.network` IOA over a rooted
spanning tree `T : RootedTree edge` of height `T.height`:
- `Input := Nat`: `invoke v r` delivers `safe(v, r)` from the §16.3 Safe Synchronizer front-end.
- `Output := Nat`: `respond v r` delivers `go(v, r)` back to the front-end.
- `Packet := BetaPacket`:
  - `.subtreeSafe r`: convergecast up tree edges `(v, T.parent v)` for `v ≠ T.root`.
  - `.pulse r`: broadcast down tree edges `(T.parent c, c)` for `c ≠ T.root`.
- Once `v` has received `safe(v, r)` and `.subtreeSafe r` from all its tree children, `v` sends
  `.subtreeSafe r` to `T.parent v` (if `v ≠ T.root`) or broadcasts `.pulse r` to its children and
  emits `go(T.root, r)` (if `v = T.root`). Non-root nodes emit `go(v, r)` and forward `.pulse r`
  to their children upon receiving `.pulse r` from `T.parent v`.

Proves:
1. **Unconditional Controller Soundness** (`beta_sound`, no fairness, no `NoStops`):
   whenever `respond v r` occurs at step `k`, EVERY node `w : Fin n` (hence every in-neighbor of `v`)
   already has `selfSafe r = true` at step `k`.
2. **Exact `2 * (n - 1)` Sync Messages per Round** (`beta_sends_le_rounds_mul_two_tree_edges`):
   total Beta sync messages across rounds `< R` are at most `R * (2 * (n - 1))`.
3. **Weak-Fairness Liveness** (`beta_live`): whenever all nodes have `selfSafe r = true` at step `k`,
   every node `v` eventually emits `respond v r` (`go(v, r)`).
4. **Parallel `O(H * (ell + wireD))` Controller Latency** (`beta_timed`): whenever all nodes have
   `selfSafe r = true` at step `k`, every node `v` emits `respond v r` by
   `time k + (2 * T.height + 1) * ell + 2 * T.height * wireD`.
-/

namespace DistributedAlgorithms.Synchronizers.Beta

open IOA
open scoped BigOperators NNReal

/-- Rooted spanning tree of height `height` embedded in `edge`. -/
structure RootedTree {n : Nat} (edge : Fin n → Fin n → Bool) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → Nat
  height : Nat
  parent_root : parent root = root
  depth_root : depth root = 0
  edge_up : ∀ v, v ≠ root → edge v (parent v) = true
  edge_down : ∀ v, v ≠ root → edge (parent v) v = true
  depth_step : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  depth_le : ∀ v, depth v ≤ height

/-- Descendant relation in `T`: `IsDescendant T v w` holds when `w` lies in `v`'s subtree. -/
inductive IsDescendant {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) :
    Fin n → Fin n → Prop where
  | refl (v : Fin n) : IsDescendant T v v
  | step {v c w : Fin n} (hc : c ≠ T.root) (hp : T.parent c = v)
      (h : IsDescendant T c w) : IsDescendant T v w

/-- Every vertex is a descendant of `T.root`. -/
lemma isDescendant_root {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) (w : Fin n) :
    IsDescendant T T.root w := by
  have hAux : ∀ d, ∀ u : Fin n, T.depth u = d → IsDescendant T T.root u := by
    intro d
    induction d with
    | zero =>
      intro u hu
      by_cases hR : u = T.root
      · subst hR; exact .refl _
      · have := T.depth_step u hR; omega
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ T.root := by intro h; rw [h, T.depth_root] at hu; omega
      have hPar : T.depth (T.parent u) = d' := by have := T.depth_step u hNe; omega
      have hDescP := ih (T.parent u) hPar
      have hLift : ∀ a b, IsDescendant T a b → ∀ c, c ≠ T.root → T.parent c = b → IsDescendant T a c := by
        intro a b hab
        induction hab with
        | refl v => intro c hc hp; exact .step hc hp (.refl c)
        | step hc' hp' _ ihd => intro c hc hp; exact .step hc' hp' (ihd c hc hp)
      exact hLift T.root (T.parent u) hDescP u hNe rfl
  exact hAux (T.depth w) w rfl

/-- Packets of Synchronizer Beta. -/
inductive BetaPacket : Type where
  | subtreeSafe (round : Nat)
  | pulse (round : Nat)
  deriving DecidableEq

instance : Nonempty BetaPacket := ⟨.pulse 0⟩

/-- Actions of Synchronizer Beta. -/
abbrev Act {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  PointToPoint.Action (Fin n) (SyncEdge edge) BetaPacket Nat Nat Empty

/-- Local state of node `v` in Synchronizer Beta. -/
structure Local (n : Nat) where
  selfSafe : Nat → Bool
  childSafe : Nat → Fin n → Bool
  sentUp : Nat → Bool
  pulseRecv : Nat → Bool
  sentDown : Nat → Fin n → Bool
  goEmitted : Nat → Bool
  stopped : Bool

def initialLocal (n : Nat) : Local n where
  selfSafe := fun _ => false
  childSafe := fun _ _ => false
  sentUp := fun _ => false
  pulseRecv := fun _ => false
  sentDown := fun _ _ => false
  goEmitted := fun _ => false
  stopped := false

/-- Node `v` has collected `safe(r)` from itself and all its tree children. -/
def subtreeReady {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge)
    (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  st.selfSafe r = true ∧ ∀ c : Fin n, c ≠ T.root → T.parent c = v → st.childSafe r c = true

/-- Node `v` is ready to broadcast `pulse r` and emit `go(v, r)`. -/
def pulseReady {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge)
    (v : Fin n) (st : Local n) (r : Nat) : Prop :=
  if v = T.root then subtreeReady T v st r else st.pulseRecv r = true

/-- Local transition relation of node `v` in Synchronizer Beta. -/
def localStep {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) (v : Fin n)
    (st : Local n) (a : Act edge) (st' : Local n) : Prop :=
  match a with
  | .invoke j r =>
      j = v ∧ st' = { st with selfSafe := Function.update st.selfSafe r true }
  | .stop j =>
      j = v ∧ st' = { st with stopped := true }
  | .send e (.subtreeSafe r) =>
      e.1.1 = v ∧ v ≠ T.root ∧ e.1.2 = T.parent v ∧ st.stopped = false ∧
      st.sentUp r = false ∧ subtreeReady T v st r ∧
      st' = { st with sentUp := Function.update st.sentUp r true }
  | .send e (.pulse r) =>
      e.1.1 = v ∧ e.1.2 ≠ T.root ∧ T.parent e.1.2 = v ∧ st.stopped = false ∧
      st.sentDown r e.1.2 = false ∧ pulseReady T v st r ∧
      st' = { st with sentDown := fun r' c => if r' = r ∧ c = e.1.2 then true else st.sentDown r' c }
  | .receive e (.subtreeSafe r) =>
      e.1.2 = v ∧
      st' = { st with childSafe := fun r' c => if r' = r ∧ c = e.1.1 then true else st.childSafe r' c }
  | .receive e (.pulse r) =>
      e.1.2 = v ∧
      st' = { st with pulseRecv := if e.1.1 = T.parent v then Function.update st.pulseRecv r true else st.pulseRecv }
  | .respond j r =>
      j = v ∧ st.stopped = false ∧ st.goEmitted r = false ∧ pulseReady T v st r ∧
      st' = { st with goEmitted := Function.update st.goEmitted r true }
  | .internal _ x => x.elim

/-- Process automaton for node `v` in Synchronizer Beta. -/
def process {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) (v : Fin n) :
    Automaton (Local n) (Act edge) where
  role a := PointToPoint.role (syncTopology edge) (.inl v) a
  initial s := s = initialLocal n
  step := localStep T v
  initialized := ⟨initialLocal n, rfl⟩
  step_labeled := by
    intro s a t h
    cases a with
    | invoke j r => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | stop j => rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    | send e pkt =>
      cases pkt <;> (rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, syncTopology])
    | receive e pkt =>
      cases pkt <;> (rcases h with ⟨rfl, _⟩; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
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
    | receive e pkt =>
      have hEq : e.1.2 = v := by
        by_contra hne; simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hRole
      subst hEq; cases pkt <;> exact ⟨_, rfl, rfl⟩
    | send _ _ =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology] at hRole; split_ifs at hRole
    | respond _ _ =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hRole; split_ifs at hRole
    | internal _ x => exact x.elim

def endpoints {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) :
    PointToPoint.Endpoints (syncTopology edge) (fun _ => Local n) BetaPacket Nat Nat Empty where
  process := process T
  interface _ _ := rfl

abbrev Config {n : Nat} (edge : Fin n → Fin n → Bool) : Type :=
  (c : PointToPoint.Component (Fin n) (SyncEdge edge)) →
    PointToPoint.LocalState (fun _ : Fin n => Local n) BetaPacket c

noncomputable def network {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) :
    Automaton (Config edge) (Act edge) :=
  PointToPoint.network (endpoints T)

def node {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (v : Fin n) : Local n :=
  s (.inl v)

def transit {n : Nat} {edge : Fin n → Fin n → Bool} (s : Config edge) (e : SyncEdge edge) : List BetaPacket :=
  s (.inr e)

/-- Per-node locally controlled task index:
- `.inl (e, r)`: send `.subtreeSafe r` on outgoing edge `e`
- `.inr (.inl (e, r))`: send `.pulse r` on outgoing edge `e`
- `.inr (.inr r)`: emit `respond v r` (`go(v, r)`) -/
abbrev NodeTask {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) : Type :=
  ({ e : SyncEdge edge // e.1.1 = v } × Nat) ⊕ ({ e : SyncEdge edge // e.1.1 = v } × Nat) ⊕ Nat

def taskOf {n : Nat} {edge : Fin n → Fin n → Bool} (v : Fin n) :
    Act edge → Option (NodeTask edge v)
  | .send e (.subtreeSafe r) => if h : e.1.1 = v then some (.inl (⟨e, h⟩, r)) else none
  | .send e (.pulse r) => if h : e.1.1 = v then some (.inr (.inl (⟨e, h⟩, r))) else none
  | .respond j r => if j = v then some (.inr (.inr r)) else none
  | _ => none

def processTasks {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) (v : Fin n) :
    TaskPartition (process T v) where
  Task := NodeTask edge v
  member t a := taskOf v a = some t
  nonempty t := by
    rcases t with ⟨e, r⟩ | ⟨e, r⟩ | r
    · exact ⟨.send e.1 (.subtreeSafe r), by simp [taskOf, e.2]⟩
    · exact ⟨.send e.1 (.pulse r), by simp [taskOf, e.2]⟩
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
      | send e pkt =>
        have hSrc : e.1.1 = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hne] at hLoc
        cases pkt with
        | subtreeSafe r => exact ⟨.inl (⟨e, hSrc⟩, r), by simp [taskOf, hSrc]⟩
        | pulse r => exact ⟨.inr (.inl (⟨e, hSrc⟩, r)), by simp [taskOf, hSrc]⟩
      | respond j r =>
        have hEq : j = v := by
          by_contra hne
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, hne] at hLoc
        exact ⟨.inr (.inr r), by simp [taskOf, hEq]⟩
      | internal _ x => exact x.elim
    · rintro ⟨t, ht⟩
      cases a with
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at ht
      | send e pkt =>
        cases pkt <;> simp only [taskOf] at ht <;> split_ifs at ht with hSrc <;>
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, syncTopology, hSrc]
      | respond j r =>
        simp only [taskOf] at ht; split_ifs at ht with hEq
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, hEq]
      | internal _ x => exact x.elim
  disjoint h1 h2 := Option.some.inj (h1.symm.trans h2)

noncomputable def tasks {n : Nat} {edge : Fin n → Fin n → Bool} (T : RootedTree edge) :
    TaskPartition (network T) :=
  PointToPoint.tasks (endpoints T) (processTasks T)

def NoStops {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Prop :=
  ∀ k j u, r.events.get? k ≠ some (.stop j, u)

def syncSends {n : Nat} {edge : Fin n → Fin n → Bool}
    (r : Path (Config edge) (Act edge)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    syncSends r k + match r.events.get? k with
      | some (.send _ _, _) => 1
      | _ => 0

section Proofs

variable {n : Nat} {edge : Fin n → Fin n → Bool} {T : RootedTree edge}
variable {r : Path (Config edge) (Act edge)}

private lemma step_node_other {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) {v : Fin n}
    (hNot : PointToPoint.role (syncTopology edge) (.inl v) a = .absent) :
    node t v = node s v := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints T) (.inl v)).role a = .absent := by
    rw [PointToPoint.family_role]; exact hNot
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_node_local {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) {v : Fin n}
    (hAct : PointToPoint.role (syncTopology edge) (.inl v) a ≠ .absent) :
    localStep T v (node s v) a (node t v) := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints T) (.inl v)).role a ≠ .absent := by
    rw [PointToPoint.family_role]; exact hAct
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_transit_send_self {s t : Config edge} {e : SyncEdge edge} {pkt : BetaPacket}
    (hStep : (network T).step s (.send e pkt) t) :
    transit t e = transit s e ++ [pkt] := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_receive_self {s t : Config edge} {e : SyncEdge edge} {pkt : BetaPacket}
    (hStep : (network T).step s (.receive e pkt) t) :
    transit s e = pkt :: transit t e := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_other {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) {e : SyncEdge edge}
    (hNe : ∀ pkt, a ≠ .send e pkt ∧ a ≠ .receive e pkt) :
    transit t e = transit s e := by
  have hPart := hStep.2 (.inr e)
  have hNone : PointToPoint.port e a = none := by
    cases a with
    | invoke _ _ | respond _ _ | stop _ => rfl
    | internal _ x => exact x.elim
    | send e' pkt => have hne : e' ≠ e := fun h => (hNe pkt).1 (by rw [h]); simp [PointToPoint.port, hne]
    | receive e' pkt => have hne : e' ≠ e := fun h => (hNe pkt).2 (by rw [h]); simp [PointToPoint.port, hne]
  have hAbs : (PointToPoint.fifo e : Automaton (List BetaPacket) (Act edge)).role a = .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, hNone]
  unfold Participates at hPart
  simp only [PointToPoint.family, hAbs, ↓reduceIte] at hPart
  exact hPart

private lemma selfSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) (u : Fin n) (r' : Nat)
    (h : (node s u).selfSafe r' = true) : (node t u).selfSafe r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h)
    | invoke _ r0 =>
      rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

private lemma childSafe_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) (v c : Fin n) (r' : Nat)
    (h : (node s v).childSafe r' c = true) : (node t v).childSafe r' c = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
      | subtreeSafe _ =>
        rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
        split_ifs
        · rfl
        · exact h

private lemma pulseRecv_preserved {s t : Config edge} {a : Act edge}
    (hStep : (network T).step s a t) (v : Fin n) (r' : Nat)
    (h : (node s v).pulseRecv r' = true) : (node t v).pulseRecv r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | internal _ x => exact x.elim
    | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact h
    | send _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
      | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact h
    | receive _ pkt =>
      cases pkt with
      | subtreeSafe _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact h
      | pulse r0 =>
        rcases hLoc with ⟨_, hE⟩; rw [hE]; dsimp only
        split_ifs
        · by_cases hr : r' = r0
          · subst hr; simp
          · simp [Function.update_of_ne hr, h]
        · exact h

/-- Helper: if `subtreeReady T v (node s v) r'` and every child's `childSafe` implies its subtree
is `selfSafe`, then every descendant `w` of `v` has `selfSafe r' = true`. -/
private lemma all_descendants_safe_of_subtreeReady {s : Config edge} {r' : Nat}
    (hChild : ∀ (v c : Fin n), c ≠ T.root → T.parent c = v → (node s v).childSafe r' c = true →
      ∀ w, IsDescendant T c w → (node s w).selfSafe r' = true)
    {v : Fin n} (hReady : subtreeReady T v (node s v) r') :
    ∀ w, IsDescendant T v w → (node s w).selfSafe r' = true := by
  intro w hw
  cases hw with
  | refl => exact hReady.1
  | step hc hp hDesc => exact hChild v _ hc hp (hReady.2 _ hc hp) w hDesc

/-- Inductive safety invariant for Synchronizer Beta:
1. Every `.subtreeSafe r'` in transit on `e = (c, p)` has `c ≠ root ∧ p = parent c` and every
   descendant of `c` has `selfSafe r' = true`.
2. Every `childSafe r' c = true` at `v` (for `c ≠ root ∧ parent c = v`) implies every descendant
   of `c` has `selfSafe r' = true`.
3. Every `.pulse r'` in transit on `e` implies ALL `w : Fin n` have `selfSafe r' = true`.
4. Every `pulseRecv r' = true` at `v` implies ALL `w : Fin n` have `selfSafe r' = true`. -/
private lemma beta_safety_inv (run : r.IsExecution (network T)) (k : Nat) :
    (∀ (e : SyncEdge edge) (r' : Nat), BetaPacket.subtreeSafe r' ∈ transit (r.stateAt k) e →
      ∀ w, IsDescendant T e.1.1 w → (node (r.stateAt k) w).selfSafe r' = true) ∧
    (∀ (v c : Fin n) (r' : Nat), c ≠ T.root → T.parent c = v → (node (r.stateAt k) v).childSafe r' c = true →
      ∀ w, IsDescendant T c w → (node (r.stateAt k) w).selfSafe r' = true) ∧
    (∀ (e : SyncEdge edge) (r' : Nat), BetaPacket.pulse r' ∈ transit (r.stateAt k) e →
      ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) ∧
    (∀ (v : Fin n) (r' : Nat), (node (r.stateAt k) v).pulseRecv r' = true →
      ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e r' hm; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hm; cases hm
    · intro v c r' _ _ hc; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at hc
    · intro e r' hm; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hm; cases hm
    · intro v r' hp; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at hp
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      rcases ih with ⟨hSubTr, hChild, hPulTr, hPulR⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. subtreeSafe in transit
        intro e r' hm w hw
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm
          exact selfSafe_preserved hStep w r' (hSubTr e r' hm w hw)
        | receive e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact selfSafe_preserved hStep w r' (hSubTr e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm) w hw)
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
            exact selfSafe_preserved hStep w r' (hSubTr e r' hm w hw)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact selfSafe_preserved hStep w r' (hSubTr e r' hO w hw)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1)
                (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hReady, _⟩
              exact selfSafe_preserved hStep w r'
                (all_descendants_safe_of_subtreeReady (fun v c hc hp hcs => hChild v c r' hc hp hcs) hReady w hw)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
            exact selfSafe_preserved hStep w r' (hSubTr e r' hm w hw)
      · -- 2. childSafe
        intro v c r' hc hp hcs w hw
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hcs
          exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
          | receive e' pkt =>
            cases pkt with
            | pulse _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
            | subtreeSafe r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hcs; dsimp only at hcs
              split_ifs at hcs with hM
              · rcases hM with ⟨rfl, rfl⟩
                have hPop := step_transit_receive_self hStep
                have hInTr : BetaPacket.subtreeSafe r' ∈ transit (r.stateAt k) e' := by rw [hPop]; exact List.mem_cons_self ..
                exact selfSafe_preserved hStep w r' (hSubTr e' r' hInTr w hw)
              · exact selfSafe_preserved hStep w r' (hChild v c r' hc hp hcs w hw)
      · -- 3. pulse in transit
        intro e r' hm w
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ | respond _ _ | stop _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hm
          exact selfSafe_preserved hStep w r' (hPulTr e r' hm w)
        | receive e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; have hPop := step_transit_receive_self hStep
            exact selfSafe_preserved hStep w r' (hPulTr e r' (by rw [hPop]; exact List.mem_cons_of_mem _ hm) w)
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
            exact selfSafe_preserved hStep w r' (hPulTr e r' hm w)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE; rw [step_transit_send_self hStep] at hm
            rcases List.mem_append.mp hm with hO | hN
            · exact selfSafe_preserved hStep w r' (hPulTr e r' hO w)
            · simp only [List.mem_singleton] at hN; subst hN
              have hLoc := step_node_local hStep (v := e.1.1)
                (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, _, _, _, hPR, _⟩
              unfold pulseReady at hPR
              split_ifs at hPR with hR
              · rw [hR] at hPR
                exact selfSafe_preserved hStep w r'
                  (all_descendants_safe_of_subtreeReady (fun v c hc hp hcs => hChild v c r' hc hp hcs) hPR w (isDescendant_root T w))
              · exact selfSafe_preserved hStep w r' (hPulR e.1.1 r' hPR w)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
            exact selfSafe_preserved hStep w r' (hPulTr e r' hm w)
      · -- 4. pulseRecv
        intro v r' hp w
        by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hp
          exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | internal _ x => exact x.elim
          | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
          | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
          | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
          | send _ pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
            | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
          | receive e' pkt =>
            cases pkt with
            | subtreeSafe _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
            | pulse r0 =>
              rcases hLoc with ⟨_, hE⟩; rw [hE] at hp; dsimp only at hp
              split_ifs at hp
              · by_cases hr : r' = r0
                · subst hr
                  have hPop := step_transit_receive_self hStep
                  have hInTr : BetaPacket.pulse r' ∈ transit (r.stateAt k) e' := by rw [hPop]; exact List.mem_cons_self ..
                  exact selfSafe_preserved hStep w r' (hPulTr e' r' hInTr w)
                · simp [Function.update_of_ne hr] at hp
                  exact selfSafe_preserved hStep w r' (hPulR v r' hp w)
              · exact selfSafe_preserved hStep w r' (hPulR v r' hp w)

/-- **§16.4.2 Beta Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Beta emits `go(v, r')` (`respond v r'`) at step `k`, EVERY node `w : Fin n`
(and hence every in-neighbor of `v`) already has `selfSafe r' = true` at step `k`. -/
theorem beta_sound (run : r.IsExecution (network T)) (k : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? k = some (.respond v r', u)) :
    ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 k (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hPR, _⟩
  have hInv := beta_safety_inv run k
  unfold pulseReady at hPR
  split_ifs at hPR with hR
  · rw [hR] at hPR
    intro w
    exact all_descendants_safe_of_subtreeReady (fun a c hc hp hcs => hInv.2.1 a c r' hc hp hcs) hPR w (isDescendant_root T w)
  · exact hInv.2.2.2 v r' hPR

/-- **§16.4.2 Beta Exact Sync Message Bound (`≤ R * 2 * (n - 1)`)**:
if no Beta packet is sent for round `r' ≥ R` by step `k`, total sync messages are at most
`R * (2 * (n - 1))` (one `.subtreeSafe` up and one `.pulse` down per non-root node per round). -/
theorem beta_sends_le_rounds_mul_two_tree_edges (run : r.IsExecution (network T)) (k R : Nat)
    (hMaxR : ∀ t < k, ∀ e pkt u, r.events.get? t = some (.send e pkt, u) →
      match pkt with | .subtreeSafe r' => r' < R | .pulse r' => r' < R) :
    syncSends r k ≤ R * (2 * (n - 1)) := by
  let nonRoots : Finset (Fin n) := Finset.univ.erase T.root
  have hCardNR : nonRoots.card = n - 1 := by
    simp [nonRoots, Finset.card_erase_of_mem (Finset.mem_univ T.root)]
  have hEq : ∀ t ≤ k,
      syncSends r t =
        (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t) v).sentUp r' then 1 else 0) +
        (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t) (T.parent c)).sentDown r' c then 1 else 0) := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends]; symm
      have h1 : ∀ v : Fin n, ∀ r', (node (r.stateAt 0) v).sentUp r' = false := by
        intro v r'; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal]
      have h2 : ∀ v c : Fin n, ∀ r', (node (r.stateAt 0) v).sentDown r' c = false := by
        intro v c r'; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal]
      simp [h1, h2]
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
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | stop j =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | respond j r0 =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | receive e' pkt' =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE])
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE])
          simp [ih', hUp, hDn]
        | send e0 pkt =>
          cases pkt with
          | subtreeSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeSafe r0) u hEv
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, hNeR, _, _, hSUF, _, hEq0⟩
            have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
              intro v c r'
              by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.subtreeSafe r0) : Act edge) = .absent
              · rw [step_node_other hStep hA]
              · rcases step_node_local hStep hA with ⟨_, _, _, _, _, _, hE⟩; rw [hE]
            have hUpSum : (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node u v).sentUp r' then 1 else 0) =
                (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentUp r' then 1 else 0) + 1 := by
              have hMemV : e0.1.1 ∈ nonRoots := Finset.mem_erase.mpr ⟨hNeR, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentUp r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentUp r' then 1 else 0) + 1 := by
                have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hAtR : (if (node u e0.1.1).sentUp r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentUp r0 then 1 else 0) + 1 := by
                  rw [hEq0]; simp [hSUF]
                have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                    (if (node u e0.1.1).sentUp r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentUp r' then 1 else 0) := by
                  intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hEq0]; simp [Function.update_of_ne hne]
                rw [hAtR, Finset.sum_congr rfl hRestR]; ring
              have hRestV : ∀ v ∈ nonRoots.erase e0.1.1,
                  (∑ r' ∈ Finset.range R, if (node u v).sentUp r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentUp r' then 1 else 0) := by
                intro v hv; have hne := (Finset.mem_erase.mp hv).1
                have hAbs : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.subtreeSafe r0) : Act edge) = .absent := by
                  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hne]
                simp [step_node_other hStep hAbs]
              rw [hAtV, Finset.sum_congr rfl hRestV]; ring
            simp only [ih', hUpSum, hDn]; ring
          | pulse r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.pulse r0) u hEv
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, hNeR, hParEq, _, hSDF, _, hEq0⟩
            have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
              intro v r'
              by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.pulse r0) : Act edge) = .absent
              · rw [step_node_other hStep hA]
              · rcases step_node_local hStep hA with ⟨_, _, _, _, _, _, hE⟩; rw [hE]
            have hDnSum : (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node u (T.parent c)).sentDown r' c then 1 else 0) =
                (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent c)).sentDown r' c then 1 else 0) + 1 := by
              have hMemC : e0.1.2 ∈ nonRoots := Finset.mem_erase.mpr ⟨hNeR, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) + 1 := by
                have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hAtR : (if (node u (T.parent e0.1.2)).sentDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r0 e0.1.2 then 1 else 0) + 1 := by
                  rw [hParEq, hEq0]; simp [hSDF]
                have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                    (if (node u (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hParEq, hEq0]; simp [hne]
                rw [hAtR, Finset.sum_congr rfl hRestR]; ring
              have hRestC : ∀ c ∈ nonRoots.erase e0.1.2,
                  (∑ r' ∈ Finset.range R, if (node u (T.parent c)).sentDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent c)).sentDown r' c then 1 else 0) := by
                intro c hc; have hne := (Finset.mem_erase.mp hc).1
                apply Finset.sum_congr rfl; intro r' _
                by_cases hP : T.parent c = e0.1.1
                · rw [hP, hEq0]; simp [hne]
                · have hAbs : PointToPoint.role (syncTopology edge) (.inl (T.parent c)) (.send e0 (.pulse r0) : Act edge) = .absent := by
                    simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hP]
                  rw [step_node_other hStep hAbs]
              rw [hAtC, Finset.sum_congr rfl hRestC]; ring
            simp only [ih', hUp, hDnSum]; ring
  rw [hEq k le_rfl]
  have h1 : (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt k) v).sentUp r' then 1 else 0) ≤
      nonRoots.card * R := by
    calc _ ≤ ∑ _v ∈ nonRoots, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = nonRoots.card * R := by simp
  have h2 : (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt k) (T.parent c)).sentDown r' c then 1 else 0) ≤
      nonRoots.card * R := by
    calc _ ≤ ∑ _c ∈ nonRoots, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro c _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = nonRoots.card * R := by simp
  rw [hCardNR] at h1 h2
  have hMul : R * (2 * (n - 1)) = (n - 1) * R + (n - 1) * R := by ring
  omega

private lemma beta_running (run : r.IsExecution (network T)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) : (node (r.stateAt k) v).stopped = false := by
  induction k with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]; have hStep := run.2 k a u hEv
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | stop j => exact (noStops k j u hEv).elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE]; exact ih
        | send _ pkt =>
          cases pkt with
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE]; exact ih
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE]; exact ih)

private lemma sentUp_witness (run : r.IsExecution (network T)) (k : Nat)
    (v : Fin n) (hv : v ≠ T.root) (r' : Nat) (hS : (node (r.stateAt k) v).sentUp r' = true) :
    ∃ j < k, ∃ u, r.events.get? j = some (.send ⟨(v, T.parent v), T.edge_up v hv⟩ (.subtreeSafe r'), u) := by
  induction k with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at hS
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hS; obtain ⟨j, hj, u, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv; rw [hPost] at hS
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | subtreeSafe r0 =>
            rcases hLoc with ⟨hSrc, _, hTgt, _, _, _, hE⟩; rw [hE] at hS; dsimp only at hS
            by_cases hr : r' = r0
            · subst hr
              have hEqE : e' = ⟨(v, T.parent v), T.edge_up v hv⟩ := Subtype.ext (Prod.ext hSrc hTgt)
              rw [hEqE] at hEv; exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
            · simp [Function.update_of_ne hr] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma sentDown_witness (run : r.IsExecution (network T)) (k : Nat)
    (c : Fin n) (hc : c ≠ T.root) (r' : Nat) (hS : (node (r.stateAt k) (T.parent c)).sentDown r' c = true) :
    ∃ j < k, ∃ u, r.events.get? j = some (.send ⟨(T.parent c, c), T.edge_down c hc⟩ (.pulse r'), u) := by
  induction k with
  | zero => have h0 := run.1 (.inl (T.parent c)); change node (r.stateAt 0) (T.parent c) = _ at h0; simp [h0, initialLocal] at hS
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hS; obtain ⟨j, hj, u, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv; rw [hPost] at hS
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl (T.parent c)) a = .absent
      · rw [step_node_other hStep hAct] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, _, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | send e' pkt =>
          cases pkt with
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hS; obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse r0 =>
            rcases hLoc with ⟨hSrc, _, _, _, _, _, hE⟩; rw [hE] at hS; dsimp only at hS
            split_ifs at hS with hM
            · rcases hM with ⟨rfl, hEqC⟩
              have hEqE : e' = ⟨(T.parent c, c), T.edge_down c hc⟩ := Subtype.ext (Prod.ext hSrc hEqC.symm)
              rw [hEqE] at hEv; exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
            · obtain ⟨j, hj, w, hJ⟩ := ih hS; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma goEmitted_witness (run : r.IsExecution (network T)) (k : Nat)
    (v : Fin n) (r' : Nat) (hG : (node (r.stateAt k) v).goEmitted r' = true) :
    ∃ j < k, ∃ u, r.events.get? j = some (.respond v r', u) := by
  induction k with
  | zero => have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at hG
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hG; obtain ⟨j, hj, u, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv; rw [hPost] at hG
      by_cases hAct : PointToPoint.role (syncTopology edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | internal _ x => exact x.elim
        | invoke _ _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hE⟩; rw [hE] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | send _ pkt =>
          cases pkt with
          | subtreeSafe _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
          | pulse _ => rcases hLoc with ⟨_, _, _, _, _, _, hE⟩; rw [hE] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩
        | receive _ pkt => cases pkt <;> (rcases hLoc with ⟨_, hE⟩; rw [hE] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩)
        | respond j' r0 =>
          rcases hLoc with ⟨hJV, _, _, _, hE⟩; rw [hE] at hG; dsimp only at hG
          by_cases hr : r' = r0
          · subst hr; subst hJV; exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
          · simp [Function.update_of_ne hr] at hG; obtain ⟨j, hj, w, hJ⟩ := ih hG; exact ⟨j, Nat.lt_succ_of_lt hj, w, hJ⟩

private lemma subtreeSafe_task_enabled (run : r.IsExecution (network T)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (hv : v ≠ T.root) (r' : Nat)
    (hNot : (node (r.stateAt k) v).sentUp r' = false)
    (hReady : subtreeReady T v (node (r.stateAt k) v) r') :
    (tasks T).Enabled ⟨.inl v, .inl (⟨⟨(v, T.parent v), T.edge_up v hv⟩, rfl⟩, r')⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let e : SyncEdge edge := ⟨(v, T.parent v), T.edge_up v hv⟩
  let family := PointToPoint.localTasks (endpoints T) (processTasks T)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints T)) family
    s (.inl v) (.inl (⟨e, rfl⟩, r'))).mpr ?_
  exact ⟨.send e (.subtreeSafe r'),
    { node s v with sentUp := Function.update (node s v).sentUp r' true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
    ⟨rfl, hv, rfl, beta_running run noStops k v, hNot, hReady, rfl⟩⟩

private lemma pulse_task_enabled (run : r.IsExecution (network T)) (noStops : NoStops r)
    (k : Nat) (c : Fin n) (hc : c ≠ T.root) (r' : Nat)
    (hNot : (node (r.stateAt k) (T.parent c)).sentDown r' c = false)
    (hReady : pulseReady T (T.parent c) (node (r.stateAt k) (T.parent c)) r') :
    (tasks T).Enabled ⟨.inl (T.parent c), .inr (.inl (⟨⟨(T.parent c, c), T.edge_down c hc⟩, rfl⟩, r'))⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let e : SyncEdge edge := ⟨(T.parent c, c), T.edge_down c hc⟩
  let family := PointToPoint.localTasks (endpoints T) (processTasks T)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints T)) family
    s (.inl (T.parent c)) (.inr (.inl (⟨e, rfl⟩, r')))).mpr ?_
  exact ⟨.send e (.pulse r'),
    { node s (T.parent c) with sentDown := fun r0 u => if r0 = r' ∧ u = c then true else (node s (T.parent c)).sentDown r0 u },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
    ⟨rfl, hc, rfl, beta_running run noStops k (T.parent c), hNot, hReady, rfl⟩⟩

private lemma go_task_enabled (run : r.IsExecution (network T)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hNot : (node (r.stateAt k) v).goEmitted r' = false)
    (hReady : pulseReady T v (node (r.stateAt k) v) r') :
    (tasks T).Enabled ⟨.inl v, .inr (.inr r')⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints T) (processTasks T)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints T)) family
    s (.inl v) (.inr (.inr r'))).mpr ?_
  exact ⟨.respond v r',
    { node s v with goEmitted := Function.update (node s v).goEmitted r' true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, beta_running run noStops k v, hNot, hReady, rfl⟩⟩

/-- Wire delivery cap for Synchronizer Beta. -/
def WireDeliveryCap (r : Path (Config edge) (Act edge)) (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ (e : SyncEdge edge) (j : Nat) (pkt : BetaPacket) (u : Config edge),
    r.events.get? j = some (.send e pkt, u) →
    ∃ j' > j, ∃ v, r.events.get? j' = some (.receive e pkt, v) ∧
      time (j' + 1) ≤ time (j + 1) + wireD

private lemma subtreeReady_mono (run : r.IsExecution (network T))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v : Fin n) (r' : Nat)
    (h : subtreeReady T v (node (r.stateAt k1) v) r') :
    subtreeReady T v (node (r.stateAt k2) v) r' := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ t' _ iht =>
    cases hEv : r.events.get? t' with
    | none => simpa [Path.stateAt, hEv] using iht
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
      rw [hP]; have hStep := run.2 t' a u hEv
      exact ⟨selfSafe_preserved hStep v r' iht.1, fun c hc hp => childSafe_preserved hStep v c r' (iht.2 c hc hp)⟩

private lemma pulseReady_mono (run : r.IsExecution (network T))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v : Fin n) (r' : Nat)
    (h : pulseReady T v (node (r.stateAt k1) v) r') :
    pulseReady T v (node (r.stateAt k2) v) r' := by
  unfold pulseReady at h ⊢
  split_ifs at h ⊢
  · exact subtreeReady_mono run h12 v r' h
  · induction k2, h12 using Nat.le_induction with
    | base => exact h
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact pulseRecv_preserved (run.2 t' a u hEv) v r' iht

/-- **§16.4.2 Beta Weak-Fairness Liveness**: whenever all nodes have `selfSafe r' = true` at step `k`,
every node `v` eventually emits `respond v r'` (`go(v, r')`). -/
theorem beta_live (fair : r.IsFairExecution (tasks T)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) := by
  have hSelfAt : ∀ w t, k ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact selfSafe_preserved (fair.1.2 t' a u hEv) w r' iht
  -- Phase 1 (Convergecast): by induction on `d = T.height - T.depth u`, every `u` reaches `subtreeReady`!
  have hConv : ∀ d, ∀ u : Fin n, T.height - T.depth u ≤ d →
      ∃ ku ≥ k, subtreeReady T u (node (r.stateAt ku) u) r' := by
    intro d
    induction d with
    | zero =>
      intro u hu
      refine ⟨k, le_rfl, hAll u, fun c hc hp => ?_⟩
      have hD1 := T.depth_step c hc; rw [hp] at hD1
      have hD2 := T.depth_le c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ T.root ∧ T.parent c = u }
      have hChildDeliv : ∀ c : Child, ∃ kc ≥ k, (node (r.stateAt kc) u).childSafe r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : T.height - T.depth c ≤ d' := by
          have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
        obtain ⟨kc0, hkc0Ge, hReadyC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, T.parent c), T.edge_up c hc⟩
        have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.subtreeSafe r'), uS) := by
          rcases fair.2 ⟨.inl c, .inl (⟨e, rfl⟩, r')⟩ with hOcc | hDis
          · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc kc0
            change taskOf c aS = some (.inl (⟨e, rfl⟩, r')) at hMemS
            cases aS with
            | send eS pktS =>
              cases pktS with
              | subtreeSafe rS =>
                simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
                have hP := Sum.inl.inj (Option.some.inj hMemS)
                have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                have hEqR : rS = r' := (Prod.mk.inj hP).2
                subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
              | pulse _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
            | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
            | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
            | internal _ x => exact x.elim
          · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kc0
            cases hS : (node (r.stateAt jD) c).sentUp r' with
            | true => obtain ⟨jS, _, uS, hEvS⟩ := sentUp_witness fair.1 jD c hc r' hS; exact ⟨jS, uS, hEvS⟩
            | false =>
              exact (hNotEnD (subtreeSafe_task_enabled fair.1 noStops jD c hc r' hS
                (subtreeReady_mono fair.1 hgeD c r' hReadyC))).elim
        obtain ⟨jS, uS, hEvS⟩ := hSent
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints T) (processTasks T) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by rw [hPostR, hEqR]; simp [e]
        refine ⟨max k (jR + 1), le_max_left _ _, ?_⟩
        have hMono : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT =>
              rcases evT with ⟨aT, uT⟩
              have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
              rw [hPT]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hMono _ (le_max_right _ _)
      classical
      choose kC hkC using hChildDeliv
      let kU := max k (Finset.univ.sup kC)
      refine ⟨kU, le_max_left _ _, hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hLe : kC ch ≤ kU := (Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _)
      have hMono : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
      exact hMono kU hLe
  -- Phase 2 (Broadcast): by induction on `d = T.depth u`, every `u` reaches `pulseReady`!
  have hBcast : ∀ d, ∀ u : Fin n, T.depth u = d → ∃ ku, pulseReady T u (node (r.stateAt ku) u) r' := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hR : u = T.root := by
        by_contra hne; have := T.depth_step u hne; omega
      subst hR
      obtain ⟨kR, _, hReadyR⟩ := hConv T.height T.root (by omega)
      exact ⟨kR, by simp [pulseReady, hReadyR]⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ T.root := by intro h; rw [h, T.depth_root] at hu; omega
      have hParD : T.depth (T.parent u) = d' := by have := T.depth_step u hNe; omega
      obtain ⟨kP, hReadyP⟩ := ih (T.parent u) hParD
      let e : SyncEdge edge := ⟨(T.parent u, u), T.edge_down u hNe⟩
      have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.pulse r'), uS) := by
        rcases fair.2 ⟨.inl (T.parent u), .inr (.inl (⟨e, rfl⟩, r'))⟩ with hOcc | hDis
        · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc kP
          change taskOf (T.parent u) aS = some (.inr (.inl (⟨e, rfl⟩, r'))) at hMemS
          cases aS with
          | send eS pktS =>
            cases pktS with
            | pulse rS =>
              simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
              have hP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMemS))
              have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
              have hEqR : rS = r' := (Prod.mk.inj hP).2
              subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
            | subtreeSafe _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
          | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
          | internal _ x => exact x.elim
        · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kP
          cases hS : (node (r.stateAt jD) (T.parent u)).sentDown r' u with
          | true => obtain ⟨jS, _, uS, hEvS⟩ := sentDown_witness fair.1 jD u hNe r' hS; exact ⟨jS, uS, hEvS⟩
          | false =>
            exact (hNotEnD (pulse_task_enabled fair.1 noStops jD u hNe r' hS
              (pulseReady_mono fair.1 hgeD (T.parent u) r' hReadyP))).elim
      obtain ⟨jS, uS, hEvS⟩ := hSent
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints T) (processTasks T) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      exact ⟨jR + 1, by simp [pulseReady, hNe, hPostR, hEqR, e]⟩
  -- Phase 3: emit `respond v r'`!
  obtain ⟨kV, hReadyV⟩ := hBcast (T.depth v) v rfl
  rcases fair.2 ⟨.inl v, .inr (.inr r')⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kV
    change taskOf v a = some (.inr (.inr r')) at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'
      have hEqR : r0 = r' := Sum.inr.inj (Sum.inr.inj (Option.some.inj hMemJ))
      subst hEqR; exact ⟨j, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ pkt => cases pkt <;> (simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ)
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kV
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true => obtain ⟨j, _, u, hEvJ⟩ := goEmitted_witness fair.1 jD v r' hG; exact ⟨j, u, hEvJ⟩
    | false =>
      exact (hNotEnD (go_task_enabled fair.1 noStops jD v r' hG (pulseReady_mono fair.1 hgeD v r' hReadyV))).elim

/-- **§16.4.2 Beta Parallel Elapsed-Time Bound (`T_ctrl = (2*H + 1)*ell + 2*H*wireD`)**:
whenever all nodes have `selfSafe r' = true` at step `k`, every node `v` emits `respond v r'`
at some step `j` with `time (j + 1) ≤ time k + (2 * T.height + 1) * ell + 2 * T.height * wireD`. -/
theorem beta_timed {bound : (tasks T).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network T)) (noStops : NoStops r)
    (clock : r.Admissible (tasks T) bound time)
    (wire : WireDeliveryCap r time wireD)
    (upCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ = some b ∧ b.val ≤ ell)
    (downCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat),
      ∃ b, bound ⟨.inl v, .inr (.inr r')⟩ = some b ∧ b.val ≤ ell)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
  have hSelfAt : ∀ w t, k ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact selfSafe_preserved (run.2 t' a u hEv) w r' iht
  -- Phase 1 (Convergecast): `subtreeReady` at `u` by `time k + d * (ell + wireD)` for `T.height - T.depth u ≤ d`!
  have hConv : ∀ d, ∀ u : Fin n, T.height - T.depth u ≤ d →
      ∃ ku ≥ k, subtreeReady T u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k + (d : ℝ≥0) * (ell + wireD) := by
    intro d
    induction d with
    | zero =>
      intro u hu
      refine ⟨k, le_rfl, ⟨hAll u, fun c hc hp => ?_⟩, by simp⟩
      have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ T.root ∧ T.parent c = u }
      have hChildBy : ∀ c : Child, ∃ kc ≥ k, (node (r.stateAt kc) u).childSafe r' c.1 = true ∧
          time kc ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : T.height - T.depth c ≤ d' := by
          have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
        obtain ⟨kc0, hkc0Ge, hReadyC, hTimeC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, T.parent c), T.edge_up c hc⟩
        have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.subtreeSafe r'), uS) ∧
            time (jS + 1) ≤ time k + (d' : ℝ≥0) * (ell + wireD) + ell := by
          cases hS : (node (r.stateAt kc0) c).sentUp r' with
          | true =>
            obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentUp_witness run kc0 c hc r' hS
            exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (hTimeC0.trans (le_add_of_nonneg_right zero_le))⟩
          | false =>
            obtain ⟨bU, hbUEq, hbULe⟩ := upCap e r'
            obtain ⟨j, hge, ⟨a, u0, hEvJ, hOr⟩, hTimeJ⟩ :=
              clock.wait ⟨.inl c, .inl (⟨e, rfl⟩, r')⟩ kc0 bU hbUEq
                (subtreeSafe_task_enabled run noStops kc0 c hc r' hS hReadyC)
            have hTimeEll : time (j + 1) ≤ time k + (d' : ℝ≥0) * (ell + wireD) + ell :=
              (hTimeJ.trans (add_le_add le_rfl hbULe)).trans (add_le_add hTimeC0 le_rfl)
            rcases hOr with hMem | hDis
            · change taskOf c a = some (.inl (⟨e, rfl⟩, r')) at hMem
              cases a with
              | send eS pktS =>
                cases pktS with
                | subtreeSafe rS =>
                  simp only [taskOf] at hMem; split_ifs at hMem with hSS
                  have hP := Sum.inl.inj (Option.some.inj hMem)
                  have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                  have hEqR : rS = r' := (Prod.mk.inj hP).2
                  subst hEqE; subst hEqR; exact ⟨j, u0, hEvJ, hTimeEll⟩
                | pulse _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
              | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
              | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
              | internal _ x => exact x.elim
            · have hPost : r.stateAt (j + 1) = u0 := by simp [Path.stateAt, hEvJ]
              cases hS1 : (node (r.stateAt (j + 1)) c).sentUp r' with
              | true =>
                obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentUp_witness run (j + 1) c hc r' hS1
                exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
              | false =>
                have hEn1 := subtreeSafe_task_enabled run noStops (j + 1) c hc r' hS1
                  (subtreeReady_mono run (Nat.le_succ_of_le hge) c r' hReadyC)
                exact (hDis (hPost ▸ hEn1)).elim
        obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
        obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS (.subtreeSafe r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by rw [hPostR, hEqR]; simp [e]
        have hTimeGoal : time (jR + 1) ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
            _ ≤ (time k + (d' : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add hTimeS le_rfl
            _ = time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
        have hTimeMax : time (max k (jR + 1)) ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          rcases le_total k (jR + 1) with h | h
          · rw [max_eq_right h]; exact hTimeGoal
          · rw [max_eq_left h]; exact le_add_of_nonneg_right zero_le
        refine ⟨max k (jR + 1), le_max_left _ _, ?_, hTimeMax⟩
        have hMono : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT =>
              rcases evT with ⟨aT, uT⟩
              have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
              rw [hPT]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hMono _ (le_max_right _ _)
      classical
      choose kC hkC using hChildBy
      let kU := max k (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        rcases le_total k (Finset.univ.sup kC) with h | h
        · rw [show kU = Finset.univ.sup kC from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
            exact (clock.mono (Nat.zero_le k)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hMaxEq]; exact (hkC cMax).2.2
        · rw [show kU = k from max_eq_left h]; exact le_add_of_nonneg_right zero_le
      refine ⟨kU, le_max_left _ _, ⟨hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩, hkUT⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hLe : kC ch ≤ kU := (Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _)
      have hMono : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2.1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
      exact hMono kU hLe
  -- Phase 2 (Broadcast): `pulseReady` at `u` by `time k + (T.height + T.depth u) * (ell + wireD)`!
  have hBcast : ∀ d, ∀ u : Fin n, T.depth u = d →
      ∃ ku, pulseReady T u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k + ((T.height + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hR : u = T.root := by by_contra hne; have := T.depth_step u hne; omega
      subst hR
      obtain ⟨kR, _, hReadyR, hTimeR⟩ := hConv T.height T.root (by omega)
      exact ⟨kR, by simp [pulseReady, hReadyR], by simpa using hTimeR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ T.root := by intro h; rw [h, T.depth_root] at hu; omega
      have hParD : T.depth (T.parent u) = d' := by have := T.depth_step u hNe; omega
      obtain ⟨kP, hReadyP, hTimeP⟩ := ih (T.parent u) hParD
      let e : SyncEdge edge := ⟨(T.parent u, u), T.edge_down u hNe⟩
      have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.pulse r'), uS) ∧
          time (jS + 1) ≤ time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell := by
        cases hS : (node (r.stateAt kP) (T.parent u)).sentDown r' u with
        | true =>
          obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentDown_witness run kP u hNe r' hS
          exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (hTimeP.trans (le_add_of_nonneg_right zero_le))⟩
        | false =>
          obtain ⟨bD, hbDEq, hbDLe⟩ := downCap e r'
          obtain ⟨j, hge, ⟨a, u0, hEvJ, hOr⟩, hTimeJ⟩ :=
            clock.wait ⟨.inl (T.parent u), .inr (.inl (⟨e, rfl⟩, r'))⟩ kP bD hbDEq
              (pulse_task_enabled run noStops kP u hNe r' hS hReadyP)
          have hTimeEll : time (j + 1) ≤ time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell :=
            (hTimeJ.trans (add_le_add le_rfl hbDLe)).trans (add_le_add hTimeP le_rfl)
          rcases hOr with hMem | hDis
          · change taskOf (T.parent u) a = some (.inr (.inl (⟨e, rfl⟩, r'))) at hMem
            cases a with
            | send eS pktS =>
              cases pktS with
              | pulse rS =>
                simp only [taskOf] at hMem; split_ifs at hMem with hSS
                have hP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMem))
                have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                have hEqR : rS = r' := (Prod.mk.inj hP).2
                subst hEqE; subst hEqR; exact ⟨j, u0, hEvJ, hTimeEll⟩
              | subtreeSafe _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
            | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | internal _ x => exact x.elim
          · have hPost : r.stateAt (j + 1) = u0 := by simp [Path.stateAt, hEvJ]
            cases hS1 : (node (r.stateAt (j + 1)) (T.parent u)).sentDown r' u with
            | true =>
              obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentDown_witness run (j + 1) u hNe r' hS1
              exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
            | false =>
              have hEn1 := pulse_task_enabled run noStops (j + 1) u hNe r' hS1
                (pulseReady_mono run (Nat.le_succ_of_le hge) (T.parent u) r' hReadyP)
              exact (hDis (hPost ▸ hEn1)).elim
      obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
      obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS (.pulse r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      refine ⟨jR + 1, by simp [pulseReady, hNe, hPostR, hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
        _ ≤ (time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add hTimeS le_rfl
        _ = time k + ((T.height + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Phase 3: emit `respond v r'` within `+ ell`!
  obtain ⟨kV, hReadyV, hTimeV⟩ := hBcast (T.depth v) v rfl
  have hTimeV' : time kV ≤ time k + ((2 * T.height : Nat) : ℝ≥0) * (ell + wireD) := by
    have hLe : ((T.height + T.depth v : Nat) : ℝ≥0) ≤ ((2 * T.height : Nat) : ℝ≥0) := by
      have := T.depth_le v; exact_mod_cast (show T.height + T.depth v ≤ 2 * T.height by omega)
    exact hTimeV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
  have hTargetEq : time k + ((2 * T.height : Nat) : ℝ≥0) * (ell + wireD) + ell =
      time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
    push_cast; ring
  cases hG : (node (r.stateAt kV) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_witness run kV v r' hG
    refine ⟨j, u, hEvJ, ?_⟩
    rw [← hTargetEq]
    exact (clock.mono hjLt).trans (hTimeV'.trans (le_add_of_nonneg_right zero_le))
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl v, .inr (.inr r')⟩ kV bG hbGEq (go_task_enabled run noStops kV v r' hG hReadyV)
    have hTimeGoal : time (j + 1) ≤ time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
      rw [← hTargetEq]
      exact (hTimeJ.trans (add_le_add le_rfl hbGLe)).trans (add_le_add hTimeV' le_rfl)
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr (.inr r')) at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'
        have hEqR : r0 = r' := Sum.inr.inj (Sum.inr.inj (Option.some.inj hMem))
        subst hEqR; exact ⟨j, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_witness run (j + 1) v r' hG1
        exact ⟨j0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        exact (hDis (hPost ▸ go_task_enabled run noStops (j + 1) v r' hG1
          (pulseReady_mono run (Nat.le_succ_of_le hge) v r' hReadyV))).elim

end Proofs

end DistributedAlgorithms.Synchronizers.Beta
