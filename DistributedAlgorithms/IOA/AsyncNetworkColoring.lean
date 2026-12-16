import Mathlib.Tactic
import DistributedAlgorithms.ResourceAllocation.Coloring

/-!
# Asynchronous network resource allocation by coloring (Lynch §20.2.2)

Each client requests its fixed resource needs in increasing color order.
A proper coloring assigns different colors to any two resources needed by the same
client. The shared Chapter 11 `NeedOrder.ofProperColoring` constructs these orders,
including the empty list for a client with no needs.

Each resource has its own manager. The manager appends received requests to a FIFO
queue and grants the head client exclusive access until its release arrives.
Requests, grants, releases, and acknowledgments travel over dedicated, reliable
asynchronous links. An inductive invariant proves that a send always finds its mailbox
empty, so a single directional slot per client and resource suffices.

Clients acquire their own resources, enter, exit, release in reverse acquisition
order, and wait for each release acknowledgment before completing. A completed
client can start another attempt. Safety holds in every reachable state.
Under weak fairness of local operations, reliable delivery, and eventual user exit,
each invocation reaches an entry and each exit reaches cleanup.

This client-directed variant uses acknowledged releases. The paper's forwarding
protocol and quantitative response-time analysis are outside the model.
-/

namespace DistributedAlgorithms.IOA.AsyncNetworkColoring

open DistributedAlgorithms.ResourceAllocation (Needs)
open DistributedAlgorithms.ResourceAllocation.Coloring (NeedOrder ProperColoring)

/-! ### 1. List and Map Helpers -/

private theorem getElem?_none_of_ge {α : Type} :
    ∀ (l : List α) (k : Nat), l.length ≤ k → l[k]? = none
  | [], _, _ => by simp
  | _ :: _, 0, h => by simp at h
  | _ :: as, k + 1, h => by
    simpa using getElem?_none_of_ge as k (Nat.le_of_succ_le_succ h)

private theorem lt_length_of_getElem?_some {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α), l[k]? = some x → k < l.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: as, k + 1, x, h => by
    simp at h
    exact Nat.succ_lt_succ (lt_length_of_getElem?_some as k x h)

private theorem exists_getElem?_of_lt {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → ∃ x, l[k]? = some x
  | [], _, h => by simp at h
  | a :: _, 0, _ => ⟨a, by simp⟩
  | _ :: as, k + 1, h => by
    obtain ⟨x, hx⟩ := exists_getElem?_of_lt as k (Nat.lt_of_succ_lt_succ h)
    exact ⟨x, by simpa using hx⟩

private theorem mem_of_getElem?_some {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α), l[k]? = some x → x ∈ l
  | [], _, _, h => by simp at h
  | a :: _, 0, x, h => by
    simp at h
    subst h
    exact List.Mem.head _
  | _ :: as, k + 1, x, h => by
    simp at h
    exact List.Mem.tail _ (mem_of_getElem?_some as k x h)

private theorem take_succ_eq_append {α : Type} :
    ∀ (l : List α) (k : Nat) (r : α),
      l[k]? = some r → l.take (k + 1) = l.take k ++ [r]
  | [], _, _, h => by simp at h
  | a :: _, 0, r, h => by
    simp at h
    subst h
    simp
  | a :: as, k + 1, r, h => by
    simp at h
    simp [take_succ_eq_append as k r h]

private theorem reverse_take_succ {α : Type} (l : List α) (k : Nat) (r : α)
    (h : l[k]? = some r) :
    (l.take (k + 1)).reverse = r :: (l.take k).reverse := by
  rw [take_succ_eq_append l k r h, List.reverse_append]
  simp

private theorem list_take_length {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | a :: as => by simp [list_take_length as]

private theorem mem_take_exists_getElem? {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α),
      x ∈ l.take k → ∃ j, j < k ∧ l[j]? = some x
  | [], _, _, h => by simp at h
  | _, 0, _, h => by simp at h
  | a :: as, k + 1, x, h => by
    simp at h
    rcases h with rfl | hmem
    · exact ⟨0, Nat.zero_lt_succ k, by simp⟩
    · obtain ⟨j, hj, hget⟩ := mem_take_exists_getElem? as k x hmem
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hget⟩

private theorem pairwise_getElem?_lt {α : Type} {P : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise P →
      ∀ {i j : Nat} {x y : α}, i < j → l[i]? = some x → l[j]? = some y → P x y
  | [], _, _, _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, hlt, _, _ => absurd hlt (Nat.lt_irrefl 0)
  | a :: as, hpw, 0, j + 1, x, y, _, hi, hj => by
    simp at hi hj
    subst hi
    exact (List.pairwise_cons.mp hpw).1 y (mem_of_getElem?_some as j y hj)
  | _ :: _, _, _ + 1, 0, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: as, hpw, i + 1, j + 1, x, y, hlt, hi, hj => by
    simp at hi hj
    exact pairwise_getElem?_lt (List.pairwise_cons.mp hpw).2
      (Nat.lt_of_succ_lt_succ hlt) hi hj

private theorem nodup_getElem?_inj {α : Type} :
    ∀ {l : List α}, l.Nodup →
      ∀ {i j : Nat} {x : α}, l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | a :: as, hnd, 0, j + 1, x, hi, hj => by
    simp at hi hj
    subst x
    exact absurd (mem_of_getElem?_some as j a hj) (List.nodup_cons.mp hnd).1
  | a :: as, hnd, i + 1, 0, x, hi, hj => by
    simp at hi hj
    subst x
    exact absurd (mem_of_getElem?_some as i a hi) (List.nodup_cons.mp hnd).1
  | _ :: as, hnd, i + 1, j + 1, x, hi, hj => by
    simp at hi hj
    exact congrArg Nat.succ (nodup_getElem?_inj (List.nodup_cons.mp hnd).2 hi hj)

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hnd : l.Nodup) (hnot : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨?_, ih hnd.2 (fun hx => hnot (List.Mem.tail _ hx))⟩
    rintro (ha | rfl)
    · exact hnd.1 ha
    · exact hnot (List.Mem.head _)

private theorem mem_of_head?_some {α : Type} {l : List α} {x : α}
    (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a as =>
    simp at h
    subst h
    exact List.Mem.head _

private theorem head?_append_of_head?_some {α : Type} {l₁ l₂ : List α} {x : α}
    (h : l₁.head? = some x) : (l₁ ++ l₂).head? = some x := by
  cases l₁ with
  | nil => simp at h
  | cons a as => simpa using h

private theorem head?_append_singleton_iff {α : Type} {l : List α} {x y : α} (hne : x ≠ y) :
    (l ++ [y]).head? = some x ↔ l.head? = some x := by
  cases l with
  | nil => simp [hne.symm]
  | cons a as => simp

private theorem mem_iff_exists_append {α : Type} :
    ∀ {l : List α} {x : α}, x ∈ l ↔ ∃ p s, l = p ++ x :: s
  | [], _ => by simp
  | a :: as, x => by
    constructor
    · intro h
      simp at h
      rcases h with rfl | hmem
      · exact ⟨[], as, rfl⟩
      · obtain ⟨p, s, rfl⟩ := (mem_iff_exists_append (l := as)).mp hmem
        exact ⟨a :: p, s, rfl⟩
    · rintro ⟨p, s, heq⟩
      rw [heq]
      simp

/-- Pointwise update for two-argument maps, reducing cleanly under `simp`. -/
def update2 {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a : α) (b : β) (v : γ) : α → β → γ :=
  fun x y => if x = a ∧ y = b then v else f x y

@[simp]
theorem update2_self {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a : α) (b : β) (v : γ) :
    update2 f a b v a b = v := by
  simp [update2]

theorem update2_of_ne {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) (a : α) (b : β) (v : γ) {x : α} {y : β}
    (h : x ≠ a ∨ y ≠ b) :
    update2 f a b v x y = f x y := by
  unfold update2
  split_ifs with heq
  · rcases h with h1 | h2
    · exact absurd heq.1 h1
    · exact absurd heq.2 h2
  · rfl

/-! ### 3. Asynchronous Network State and Transitions -/

/-- Messages sent from a client to a resource manager. -/
inductive C2MMsg where
  | req
  | rel
  deriving DecidableEq, Repr

/-- Messages sent from a resource manager to a client. -/
inductive M2CMsg where
  | grant
  | ack
  deriving DecidableEq, Repr

/-- Local control phase of a client. -/
inductive ClientPhase (R : Type) where
  | idle
  | acquiring (k : Nat)
  | waitGrant (k : Nat)
  | critical
  | releasing
  | waitAck (r : R)
  deriving DecidableEq, Repr

/-- Global network state: strictly separated per-client state, per-resource manager state,
and directional client/manager wire mailboxes. -/
structure State (n : Nat) (R : Type) where
  /-- Client-local control phase. -/
  phase : Fin n → ClientPhase R
  /-- Client-local stack of currently held resources (most recently acquired at head). -/
  held : Fin n → List R
  /-- Manager-local FIFO request queue per resource; head owns grant/release rights. -/
  mgrQueue : R → List (Fin n)
  /-- Manager-local flag indicating whether the current queue head has been sent a grant. -/
  mgrGranted : R → Bool
  /-- Manager-local flag indicating a release from client `i` was processed and awaits ack send. -/
  mgrAckPending : R → Fin n → Bool
  /-- Client-to-manager one-slot directional mailbox on dedicated link `(i, r)`. -/
  c2m : Fin n → R → Option C2MMsg
  /-- Manager-to-client one-slot directional mailbox on dedicated link `(r, i)`. -/
  m2c : R → Fin n → Option M2CMsg

/-- Legal initial state: all clients idle, all queues/mailboxes empty. -/
def initState (n : Nat) (R : Type) : State n R where
  phase := fun _ => .idle
  held := fun _ => []
  mgrQueue := fun _ => []
  mgrGranted := fun _ => false
  mgrAckPending := fun _ _ => false
  c2m := fun _ _ => none
  m2c := fun _ _ => none

theorem state_eq_of_fields {n : Nat} {R : Type} {s₁ s₂ : State n R}
    (h1 : ∀ i, s₁.phase i = s₂.phase i)
    (h2 : ∀ i, s₁.held i = s₂.held i)
    (h3 : ∀ r, s₁.mgrQueue r = s₂.mgrQueue r)
    (h4 : ∀ r, s₁.mgrGranted r = s₂.mgrGranted r)
    (h5 : ∀ r i, s₁.mgrAckPending r i = s₂.mgrAckPending r i)
    (h6 : ∀ i r, s₁.c2m i r = s₂.c2m i r)
    (h7 : ∀ r i, s₁.m2c r i = s₂.m2c r i) : s₁ = s₂ := by
  cases s₁
  cases s₂
  congr 1
  · funext i; exact h1 i
  · funext i; exact h2 i
  · funext r; exact h3 r
  · funext r; exact h4 r
  · funext r i; exact h5 r i
  · funext i r; exact h6 i r
  · funext r i; exact h7 r i

/-- Protocol actions: send and receive are strictly separated; each action accesses only
one local endpoint and (for receives) the single message consumed. -/
inductive Action (n : Nat) (R : Type) where
  | invoke (i : Fin n)
  | sendReq (i : Fin n) (r : R)
  | recvReq (r : R) (i : Fin n)
  | sendGrant (r : R) (i : Fin n)
  | recvGrant (i : Fin n) (r : R)
  | enter (i : Fin n)
  | exit (i : Fin n)
  | sendRel (i : Fin n) (r : R)
  | recvRel (r : R) (i : Fin n)
  | sendAck (r : R) (i : Fin n)
  | recvAck (i : Fin n) (r : R)
  | complete (i : Fin n)
  | idle
  deriving DecidableEq, Repr

/-- Local enablement predicate for each action. Note that send actions depend strictly on
local endpoint state and never inspect remote endpoints or outgoing mailbox emptiness. -/
abbrev Enabled {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : Action n R → State n R → Prop
  | .invoke i, s => s.phase i = .idle
  | .sendReq i r, s => ∃ m, s.phase i = .acquiring m ∧ (ord.list i)[m]? = some r
  | .recvReq r i, s => s.c2m i r = some .req
  | .sendGrant r i, s => (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = false
  | .recvGrant i r, s =>
      ∃ m, s.phase i = .waitGrant m ∧ (ord.list i)[m]? = some r ∧ s.m2c r i = some .grant
  | .enter i, s => s.phase i = .acquiring (ord.list i).length
  | .exit i, s => s.phase i = .critical
  | .sendRel i r, s => s.phase i = .releasing ∧ (s.held i).head? = some r
  | .recvRel r i, s =>
      s.c2m i r = some .rel ∧ (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true
  | .sendAck r i, s => s.mgrAckPending r i = true
  | .recvAck i r, s => s.phase i = .waitAck r ∧ s.m2c r i = some .ack
  | .complete i, s => s.phase i = .releasing ∧ s.held i = []
  | .idle, _ => True

/-- Deterministic state effect of an enabled action. -/
def applyAction {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
    (_ord : NeedOrder needs color) (s : State n R) : Action n R → State n R
  | .invoke i =>
      { s with phase := Function.update s.phase i (.acquiring 0) }
  | .sendReq i r =>
      match s.phase i with
      | .acquiring m =>
          { s with
            phase := Function.update s.phase i (.waitGrant m)
            c2m := update2 s.c2m i r (some .req) }
      | _ => s
  | .recvReq r i =>
      { s with
        c2m := update2 s.c2m i r none
        mgrQueue := Function.update s.mgrQueue r (s.mgrQueue r ++ [i]) }
  | .sendGrant r i =>
      { s with
        mgrGranted := Function.update s.mgrGranted r true
        m2c := update2 s.m2c r i (some .grant) }
  | .recvGrant i r =>
      match s.phase i with
      | .waitGrant m =>
          { s with
            m2c := update2 s.m2c r i none
            held := Function.update s.held i (r :: s.held i)
            phase := Function.update s.phase i (.acquiring (m + 1)) }
      | _ => s
  | .enter i =>
      { s with phase := Function.update s.phase i .critical }
  | .exit i =>
      { s with phase := Function.update s.phase i .releasing }
  | .sendRel i r =>
      { s with
        held := Function.update s.held i (s.held i).tail
        phase := Function.update s.phase i (.waitAck r)
        c2m := update2 s.c2m i r (some .rel) }
  | .recvRel r i =>
      { s with
        c2m := update2 s.c2m i r none
        mgrQueue := Function.update s.mgrQueue r (s.mgrQueue r).tail
        mgrGranted := Function.update s.mgrGranted r false
        mgrAckPending := update2 s.mgrAckPending r i true }
  | .sendAck r i =>
      { s with
        mgrAckPending := update2 s.mgrAckPending r i false
        m2c := update2 s.m2c r i (some .ack) }
  | .recvAck i r =>
      { s with
        m2c := update2 s.m2c r i none
        phase := Function.update s.phase i .releasing }
  | .complete i =>
      { s with phase := Function.update s.phase i .idle }
  | .idle => s

/-- Legal one-step transition relation (no invariants or future outcomes baked in). -/
def Step {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) (a : Action n R) (s' : State n R) : Prop :=
  Enabled ord a s ∧ s' = applyAction ord s a

/-- States reachable from `initState` by finitely many legal steps. -/
inductive Reachable {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} (ord : NeedOrder needs color) :
    State n R → Prop
  | init : Reachable ord (initState n R)
  | step {s a s'} : Reachable ord s → Step ord s a s' → Reachable ord s'

/-- Computable boolean enablement check (used for executable finite trace verification). -/
def enabledBool {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (a : Action n R) (s : State n R) : Bool :=
  match a with
  | .invoke i => decide (s.phase i = .idle)
  | .sendReq i r =>
      match s.phase i with
      | .acquiring m => decide ((ord.list i)[m]? = some r)
      | _ => false
  | .recvReq r i => decide (s.c2m i r = some .req)
  | .sendGrant r i => decide ((s.mgrQueue r).head? = some i) && !s.mgrGranted r
  | .recvGrant i r =>
      match s.phase i with
      | .waitGrant m => decide ((ord.list i)[m]? = some r) && decide (s.m2c r i = some .grant)
      | _ => false
  | .enter i => decide (s.phase i = .acquiring (ord.list i).length)
  | .exit i => decide (s.phase i = .critical)
  | .sendRel i r => decide (s.phase i = .releasing) && decide ((s.held i).head? = some r)
  | .recvRel r i =>
      decide (s.c2m i r = some .rel) && decide ((s.mgrQueue r).head? = some i) && s.mgrGranted r
  | .sendAck r i => s.mgrAckPending r i
  | .recvAck i r => decide (s.phase i = .waitAck r) && decide (s.m2c r i = some .ack)
  | .complete i => decide (s.phase i = .releasing) && decide (s.held i = [])
  | .idle => true

theorem enabledBool_eq_true_iff {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (a : Action n R) (s : State n R) :
    enabledBool ord a s = true ↔ Enabled ord a s := by
  cases a with
  | invoke i => simp [enabledBool, Enabled]
  | sendReq i r =>
    simp only [enabledBool, Enabled]
    cases hph : s.phase i <;> simp
  | recvReq r i => simp [enabledBool, Enabled]
  | sendGrant r i => simp [enabledBool, Enabled]
  | recvGrant i r =>
    simp only [enabledBool, Enabled]
    cases hph : s.phase i <;> simp
  | enter i => simp [enabledBool, Enabled]
  | exit i => simp [enabledBool, Enabled]
  | sendRel i r => simp [enabledBool, Enabled]
  | recvRel r i => simp [enabledBool, Enabled, and_assoc]
  | sendAck r i => simp [enabledBool, Enabled]
  | recvAck i r => simp [enabledBool, Enabled]
  | complete i => simp [enabledBool, Enabled]
  | idle => simp [enabledBool, Enabled]

/-! ### 4. Inductive Endpoint-and-Wire Correspondence Invariant -/

/-- Client `i` is currently awaiting a grant specifically for resource `r`. -/
abbrev WaitingFor {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) (i : Fin n) (r : R) : Prop :=
  ∃ m, s.phase i = .waitGrant m ∧ (ord.list i)[m]? = some r

/-- Exact 8-phase lifecycle of the `(client i, resource r)` link and endpoints. -/
inductive LinkPhase where
  | absent
  | reqInFlight
  | queued
  | grantInFlight
  | held
  | relInFlight
  | ackPending
  | ackInFlight
  deriving DecidableEq, Repr

/-- Exact correspondence between client `i`, manager `r`, and mailboxes `(c2m i r, m2c r i)`. -/
abbrev LinkHolds {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) (i : Fin n) (r : R) : LinkPhase → Prop
  | .absent =>
      r ∉ s.held i ∧ ¬ WaitingFor ord s i r ∧ s.phase i ≠ .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = none ∧
      i ∉ s.mgrQueue r ∧ s.mgrAckPending r i = false
  | .reqInFlight =>
      r ∉ s.held i ∧ WaitingFor ord s i r ∧ s.phase i ≠ .waitAck r ∧
      s.c2m i r = some .req ∧ s.m2c r i = none ∧
      i ∉ s.mgrQueue r ∧ s.mgrAckPending r i = false
  | .queued =>
      r ∉ s.held i ∧ WaitingFor ord s i r ∧ s.phase i ≠ .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = none ∧
      i ∈ s.mgrQueue r ∧ ((s.mgrQueue r).head? = some i → s.mgrGranted r = false) ∧
      s.mgrAckPending r i = false
  | .grantInFlight =>
      r ∉ s.held i ∧ WaitingFor ord s i r ∧ s.phase i ≠ .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = some .grant ∧
      (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true ∧
      s.mgrAckPending r i = false
  | .held =>
      r ∈ s.held i ∧ ¬ WaitingFor ord s i r ∧ s.phase i ≠ .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = none ∧
      (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true ∧
      s.mgrAckPending r i = false
  | .relInFlight =>
      r ∉ s.held i ∧ ¬ WaitingFor ord s i r ∧ s.phase i = .waitAck r ∧
      s.c2m i r = some .rel ∧ s.m2c r i = none ∧
      (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true ∧
      s.mgrAckPending r i = false
  | .ackPending =>
      r ∉ s.held i ∧ ¬ WaitingFor ord s i r ∧ s.phase i = .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = none ∧
      i ∉ s.mgrQueue r ∧ s.mgrAckPending r i = true
  | .ackInFlight =>
      r ∉ s.held i ∧ ¬ WaitingFor ord s i r ∧ s.phase i = .waitAck r ∧
      s.c2m i r = none ∧ s.m2c r i = some .ack ∧
      i ∉ s.mgrQueue r ∧ s.mgrAckPending r i = false

/-- Client-local consistency between `phase i` and `held i`. -/
abbrev PhaseOk {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) (i : Fin n) : Prop :=
  match s.phase i with
  | .idle => s.held i = []
  | .acquiring m => m = (s.held i).length
  | .waitGrant m => m = (s.held i).length ∧ m < (ord.list i).length
  | .critical => (s.held i).length = (ord.list i).length
  | .releasing => True
  | .waitAck r => (ord.list i)[(s.held i).length]? = some r

/-- Reachable inductive invariant relating all clients, managers, queues, and mailboxes. -/
structure Inv {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) : Prop where
  held_le : ∀ i, (s.held i).length ≤ (ord.list i).length
  held_eq : ∀ i, s.held i = ((ord.list i).take (s.held i).length).reverse
  phase_ok : ∀ i, PhaseOk ord s i
  queue_nodup : ∀ r, (s.mgrQueue r).Nodup
  granted_ne_nil : ∀ r, s.mgrGranted r = true → s.mgrQueue r ≠ []
  link : ∀ i r, ∃ p : LinkPhase, LinkHolds ord s i r p

section InvariantExtraction

variable {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
variable {ord : NeedOrder needs color} {s : State n R}

theorem link_of_c2m_req (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : s.c2m i r = some .req) : LinkHolds ord s i r .reqInFlight := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_c2m_rel (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : s.c2m i r = some .rel) : LinkHolds ord s i r .relInFlight := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_m2c_grant (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : s.m2c r i = some .grant) : LinkHolds ord s i r .grantInFlight := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_m2c_ack (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : s.m2c r i = some .ack) : LinkHolds ord s i r .ackInFlight := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_ackPending (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : s.mgrAckPending r i = true) : LinkHolds ord s i r .ackPending := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_mem_held (hInv : Inv ord s) {i : Fin n} {r : R}
    (h : r ∈ s.held i) : LinkHolds ord s i r .held := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_head_not_granted (hInv : Inv ord s) {i : Fin n} {r : R}
    (hh : (s.mgrQueue r).head? = some i) (hg : s.mgrGranted r = false) :
    LinkHolds ord s i r .queued := by
  obtain ⟨p, hp⟩ := hInv.link i r
  have hmem : i ∈ s.mgrQueue r := mem_of_head?_some hh
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem link_of_absent_cond (hInv : Inv ord s) {i : Fin n} {r : R}
    (h1 : r ∉ s.held i) (h2 : ¬ WaitingFor ord s i r) (h3 : s.phase i ≠ .waitAck r) :
    LinkHolds ord s i r .absent := by
  obtain ⟨p, hp⟩ := hInv.link i r
  cases p <;> simp [LinkHolds] at hp <;> simp_all [LinkHolds]

theorem not_mem_held_of_getElem?_at_len (hInv : Inv ord s) {i : Fin n} {r : R}
    (hget : (ord.list i)[(s.held i).length]? = some r) : r ∉ s.held i := by
  intro hmem
  rw [hInv.held_eq i, List.mem_reverse] at hmem
  obtain ⟨j, hjlt, hjget⟩ := mem_take_exists_getElem? (ord.list i) (s.held i).length r hmem
  have heq : j = (s.held i).length := nodup_getElem?_inj (ord.nodup i) hjget hget
  omega

theorem held_mem_lt_color (hInv : Inv ord s) {i : Fin n} {r r' : R} {idx : Nat}
    (hr : r ∈ s.held i) (hidx : (s.held i).length ≤ idx)
    (hr' : (ord.list i)[idx]? = some r') : color r < color r' := by
  rw [hInv.held_eq i, List.mem_reverse] at hr
  obtain ⟨j, hjlt, hjget⟩ := mem_take_exists_getElem? (ord.list i) (s.held i).length r hr
  exact pairwise_getElem?_lt (ord.strictlyOrdered i) (Nat.lt_of_lt_of_le hjlt hidx) hjget hr'

theorem idle_link_absent (hInv : Inv ord s) {i : Fin n}
    (hidle : s.phase i = .idle) (r : R) : LinkHolds ord s i r .absent := by
  have hpok := hInv.phase_ok i
  simp only [PhaseOk, hidle] at hpok
  have hnotHeld : r ∉ s.held i := by simp [hpok]
  have hnotWait : ¬ WaitingFor ord s i r := by
    rintro ⟨m, hm, _⟩; rw [hidle] at hm; cases hm
  have hnotAck : s.phase i ≠ .waitAck r := by rw [hidle]; intro h; cases h
  exact link_of_absent_cond hInv hnotHeld hnotWait hnotAck

end InvariantExtraction

/-! ### 5. Invariant Preservation Proof -/

section InvariantPreservation

variable {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
variable {ord : NeedOrder needs color}

omit [DecidableEq R] in
theorem inv_init : Inv ord (initState n R) where
  held_le _ := by simp [initState]
  held_eq _ := by simp [initState]
  phase_ok _ := by simp [PhaseOk, initState]
  queue_nodup _ := by simp [initState]
  granted_ne_nil _ h := by simp [initState] at h
  link i r := ⟨.absent, by
    refine ⟨?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
    · simp [initState]
    · rintro ⟨m, hm, _⟩; simp [initState] at hm
    · simp [initState]
    · simp [initState]⟩

omit [DecidableEq R] in
private theorem step_inv_phase_only {s : State n R} {i₀ : Fin n} {ph' : ClientPhase R}
    (hInv : Inv ord s)
    (hpok' : PhaseOk ord { s with phase := Function.update s.phase i₀ ph' } i₀)
    (hwait : ∀ r, WaitingFor ord { s with phase := Function.update s.phase i₀ ph' } i₀ r ↔
        WaitingFor ord s i₀ r)
    (hack : ∀ r, (ph' = .waitAck r) ↔ (s.phase i₀ = .waitAck r)) :
    Inv ord { s with phase := Function.update s.phase i₀ ph' } := by
  let s' : State n R := { s with phase := Function.update s.phase i₀ ph' }
  refine ⟨hInv.held_le, hInv.held_eq, ?_, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; exact hpok'
    · have hph : s'.phase i = s.phase i := by simp [s', hi]
      change PhaseOk ord s' i
      simpa only [PhaseOk, hph] using hInv.phase_ok i
  · intro i r
    obtain ⟨p, hp⟩ := hInv.link i r
    refine ⟨p, ?_⟩
    change LinkHolds ord s' i r p
    by_cases hi : i = i₀
    · subst hi
      have hw := hwait r
      have ha := hack r
      have hph : s'.phase i = ph' := by simp [s']
      cases p <;> simp only [LinkHolds, hph] at hp ⊢ <;>
        exact by
          rcases hp with h
          simp_all [s']
    · have hph : s'.phase i = s.phase i := by simp [s', hi]
      have hw : WaitingFor ord s' i r ↔ WaitingFor ord s i r := by
        simp [WaitingFor, hph]
      cases p <;> simp only [LinkHolds, hph, hw] at hp ⊢ <;> exact hp

private theorem step_inv_sendReq {s : State n R} {i₀ : Fin n} {r₀ : R} {m : Nat}
    (hInv : Inv ord s) (hph : s.phase i₀ = .acquiring m)
    (hget : (ord.list i₀)[m]? = some r₀) :
    Inv ord (applyAction ord s (.sendReq i₀ r₀)) := by
  have hm_len : m = (s.held i₀).length := by
    have h := hInv.phase_ok i₀; simpa only [PhaseOk, hph] using h
  have hm_lt : m < (ord.list i₀).length := lt_length_of_getElem?_some (ord.list i₀) m r₀ hget
  have hr₀_not_held : r₀ ∉ s.held i₀ := by
    apply not_mem_held_of_getElem?_at_len hInv
    rw [← hm_len]; exact hget
  have hnotWait0 : ¬ WaitingFor ord s i₀ r₀ := by
    rintro ⟨m', hm', _⟩; rw [hph] at hm'; cases hm'
  have hnotAck0 : s.phase i₀ ≠ .waitAck r₀ := by rw [hph]; intro h; cases h
  have habs := link_of_absent_cond hInv hr₀_not_held hnotWait0 hnotAck0
  simp only [applyAction, hph]
  let s' : State n R :=
    { s with
      phase := Function.update s.phase i₀ (.waitGrant m)
      c2m := update2 s.c2m i₀ r₀ (some .req) }
  change Inv ord s'
  refine ⟨hInv.held_le, hInv.held_eq, ?_, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simpa [PhaseOk, s', Function.update_apply, hm_len] using hm_lt
    · have h : s'.phase i = s.phase i := by simp [s', hi]
      change PhaseOk ord s' i
      simpa only [PhaseOk, h] using hInv.phase_ok i
  · intro i r
    by_cases hir : i = i₀ ∧ r = r₀
    · obtain ⟨hi, hr⟩ := hir
      subst i r
      refine ⟨.reqInFlight, ?_⟩
      simp only [LinkHolds, s', Function.update_apply, ↓reduceIte, update2_self]
      refine ⟨hr₀_not_held, ⟨m, by simp, hget⟩,
        (by simp), (by simp), habs.2.2.2.2.1, habs.2.2.2.2.2.1, habs.2.2.2.2.2.2⟩
    · obtain ⟨p, hp⟩ := hInv.link i r
      refine ⟨p, ?_⟩

      have hc2m : s'.c2m i r = s.c2m i r := by
        apply update2_of_ne; tauto
      by_cases hi : i = i₀
      · subst hi
        have hrne : r ≠ r₀ := fun heq => hir ⟨rfl, heq⟩
        have hph' : s'.phase i = .waitGrant m := by simp [s']
        have hw1 : ¬ WaitingFor ord s i r := by
          rintro ⟨m', hm', _⟩; rw [hph] at hm'; cases hm'
        have hw2 : ¬ WaitingFor ord s' i r := by
          rintro ⟨m', hm', hget'⟩
          rw [hph'] at hm'
          cases hm'
          rw [hget] at hget'
          exact hrne (Option.some.inj hget').symm
        have ha1 : s.phase i ≠ .waitAck r := by rw [hph]; intro h; cases h
        have ha2 : s'.phase i ≠ .waitAck r := by rw [hph']; intro h; cases h
        cases p <;> simp only [LinkHolds] at hp ⊢ <;> simp_all [s']
      · have hph' : s'.phase i = s.phase i := by simp [s', hi]
        have hw : WaitingFor ord s' i r ↔ WaitingFor ord s i r := by simp [WaitingFor, hph']
        cases p <;> simp only [LinkHolds, hph', hc2m, hw] at hp ⊢ <;> exact hp

private theorem step_inv_recvReq {s : State n R} {r₀ : R} {i₀ : Fin n}
    (hInv : Inv ord s) (hreq : s.c2m i₀ r₀ = some .req) :
    Inv ord (applyAction ord s (.recvReq r₀ i₀)) := by
  have hlink := link_of_c2m_req hInv hreq
  let s' : State n R := applyAction ord s (.recvReq r₀ i₀)
  refine ⟨hInv.held_le, hInv.held_eq, hInv.phase_ok, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r = r₀
    · subst hr
      simpa [s', applyAction, Function.update_apply] using
        nodup_append_singleton (hInv.queue_nodup r) hlink.2.2.2.2.2.1
    · simpa [s', applyAction, Function.update_apply, hr] using hInv.queue_nodup r
  · intro r hg
    by_cases hr : r = r₀
    · subst hr
      simp [applyAction]
    · simpa [s', applyAction, Function.update_apply, hr] using hInv.granted_ne_nil r hg
  · intro i r
    by_cases hir : i = i₀ ∧ r = r₀
    · obtain ⟨hi, hr⟩ := hir
      subst i r
      refine ⟨.queued, ?_⟩
      refine ⟨hlink.1, hlink.2.1, hlink.2.2.1, ?_, hlink.2.2.2.2.1, ?_, ?_, hlink.2.2.2.2.2.2⟩
      · simp [applyAction]
      · simp [applyAction]
      · intro hhead
        simp only [applyAction, Function.update_apply, ↓reduceIte] at hhead
        cases hq : s.mgrQueue r₀ with
        | nil =>
          cases hg : s.mgrGranted r₀ with
          | false => exact hg
          | true => exact (hInv.granted_ne_nil r₀ hg hq).elim
        | cons a as =>
          rw [hq] at hhead
          simp at hhead
          subst a
          exact absurd (by rw [hq]; exact List.Mem.head _) hlink.2.2.2.2.2.1
    · obtain ⟨p, hp⟩ := hInv.link i r
      refine ⟨p, ?_⟩
      change LinkHolds ord s' i r p
      have hc2m : s'.c2m i r = s.c2m i r := by
        simp only [s', applyAction]
        apply update2_of_ne; tauto
      by_cases hr : r = r₀
      · subst hr
        have hine : i ≠ i₀ := fun heq => hir ⟨heq, rfl⟩
        have hq : s'.mgrQueue r = s.mgrQueue r ++ [i₀] := by
          simp [s', applyAction]
        have hmem : i ∈ s'.mgrQueue r ↔ i ∈ s.mgrQueue r := by
          rw [hq]; simp [hine]
        have hhd : (s'.mgrQueue r).head? = some i ↔ (s.mgrQueue r).head? = some i := by
          rw [hq]; exact head?_append_singleton_iff hine
        cases p <;> simp only [LinkHolds, hc2m] at hp ⊢ <;>
          simp only [hmem, hhd] at hp ⊢ <;> exact hp
      · have hq : s'.mgrQueue r = s.mgrQueue r := by
          simp [s', applyAction, hr]
        cases p <;> simp only [LinkHolds, hc2m, hq] at hp ⊢ <;> exact hp

private theorem step_inv_sendGrant {s : State n R} {r₀ : R} {i₀ : Fin n}
    (hInv : Inv ord s) (hhead : (s.mgrQueue r₀).head? = some i₀) (hg : s.mgrGranted r₀ = false) :
    Inv ord (applyAction ord s (.sendGrant r₀ i₀)) := by
  have hlink := link_of_head_not_granted hInv hhead hg
  let s' : State n R := applyAction ord s (.sendGrant r₀ i₀)
  refine ⟨hInv.held_le, hInv.held_eq, hInv.phase_ok, hInv.queue_nodup, ?_, ?_⟩
  · intro r hg'
    by_cases hr : r = r₀
    · subst hr
      intro hnil
      change s.mgrQueue r = [] at hnil
      rw [hnil] at hhead
      simp at hhead
    · have : s.mgrGranted r = true := by
        simpa [s', applyAction, Function.update_apply, hr] using hg'
      exact hInv.granted_ne_nil r this
  · intro i r
    by_cases hir : i = i₀ ∧ r = r₀
    · obtain ⟨hi, hr⟩ := hir
      subst i r
      refine ⟨.grantInFlight, ?_⟩
      refine ⟨hlink.1, hlink.2.1, hlink.2.2.1, hlink.2.2.2.1, ?_, hhead, ?_, hlink.2.2.2.2.2.2.2⟩
      · simp [applyAction]
      · simp [applyAction]
    · obtain ⟨p, hp⟩ := hInv.link i r
      refine ⟨p, ?_⟩
      change LinkHolds ord s' i r p
      have hm2c : s'.m2c r i = s.m2c r i := by
        simp only [s', applyAction]
        apply update2_of_ne; tauto
      by_cases hr : r = r₀
      · subst hr
        have hine : i ≠ i₀ := fun heq => hir ⟨heq, rfl⟩
        have hnotHead : (s.mgrQueue r).head? ≠ some i := by
          rw [hhead]; intro heq; exact hine (Option.some.inj heq).symm
        cases p <;> simp only [LinkHolds, hm2c] at hp ⊢
        · exact hp
        · exact hp
        · refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
            fun hh => absurd hh hnotHead, hp.2.2.2.2.2.2.2⟩
        · exact absurd hp.2.2.2.2.2.1 hnotHead
        · exact absurd hp.2.2.2.2.2.1 hnotHead
        · exact absurd hp.2.2.2.2.2.1 hnotHead
        · exact hp
        · exact hp
      · have hgr : s'.mgrGranted r = s.mgrGranted r := by
          simp [s', applyAction, hr]
        cases p <;> simp only [LinkHolds, hm2c, hgr] at hp ⊢ <;> exact hp

private theorem step_inv_recvGrant {s : State n R} {i₀ : Fin n} {r₀ : R} {m : Nat}
    (hInv : Inv ord s) (hph : s.phase i₀ = .waitGrant m)
    (hget : (ord.list i₀)[m]? = some r₀) (hm2c : s.m2c r₀ i₀ = some .grant) :
    Inv ord (applyAction ord s (.recvGrant i₀ r₀)) := by
  have hlink := link_of_m2c_grant hInv hm2c
  have hpok0 := hInv.phase_ok i₀
  simp only [PhaseOk, hph] at hpok0
  rcases hpok0 with ⟨hm_len, hm_lt⟩
  simp only [applyAction, hph]
  let s' : State n R :=
    { s with
      m2c := update2 s.m2c r₀ i₀ none
      held := Function.update s.held i₀ (r₀ :: s.held i₀)
      phase := Function.update s.phase i₀ (.acquiring (m + 1)) }
  change Inv ord s'
  refine ⟨?_, ?_, ?_, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [s']; omega
    · simpa [s', Function.update_apply, hi] using hInv.held_le i
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [s', Function.update_apply, ↓reduceIte, List.length_cons]
      rw [← hm_len, reverse_take_succ (ord.list i) m r₀ hget, hm_len, ← hInv.held_eq i]
    · simpa [s', Function.update_apply, hi] using hInv.held_eq i
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [PhaseOk, s', hm_len]
    · have h1 : s'.phase i = s.phase i := by simp [s', hi]
      have h2 : s'.held i = s.held i := by simp [s', hi]
      change PhaseOk ord s' i
      simpa [PhaseOk, h1, h2] using hInv.phase_ok i
  · intro i r
    by_cases hir : i = i₀ ∧ r = r₀
    · obtain ⟨hi, hr⟩ := hir
      subst i r
      refine ⟨.held, ?_⟩
      simp only [LinkHolds, s', Function.update_apply, ↓reduceIte, update2_self]
      refine ⟨List.Mem.head _, ?_, (by simp), hlink.2.2.2.1, (by simp),
        hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2.1, hlink.2.2.2.2.2.2.2⟩
      rintro ⟨m', hm', _⟩; simp at hm'
    · obtain ⟨p, hp⟩ := hInv.link i r
      refine ⟨p, ?_⟩

      have hm2c' : s'.m2c r i = s.m2c r i := by
        apply update2_of_ne; tauto
      by_cases hi : i = i₀
      · subst hi
        have hrne : r ≠ r₀ := fun heq => hir ⟨rfl, heq⟩
        have hmem : r ∈ s'.held i ↔ r ∈ s.held i := by
          simp [s', hrne]
        have hw1 : ¬ WaitingFor ord s i r := by
          rintro ⟨m', hm', hget'⟩
          rw [hph] at hm'; cases hm'
          rw [hget] at hget'
          exact hrne (Option.some.inj hget').symm
        have hw2 : ¬ WaitingFor ord s' i r := by
          rintro ⟨m', hm', _⟩; simp [s'] at hm'
        have ha1 : s.phase i ≠ .waitAck r := by rw [hph]; intro h; cases h
        have ha2 : s'.phase i ≠ .waitAck r := by simp [s']
        cases p <;> simp only [LinkHolds] at hp ⊢ <;> simp_all [s']
      · have hph' : s'.phase i = s.phase i := by simp [s', hi]
        have hhd' : s'.held i = s.held i := by simp [s', hi]
        have hw : WaitingFor ord s' i r ↔ WaitingFor ord s i r := by simp [WaitingFor, hph']
        cases p <;> simp only [LinkHolds, hph', hhd', hm2c', hw] at hp ⊢ <;> exact hp

private theorem step_inv_sendRel {s : State n R} {i₀ : Fin n} {r₀ : R}
    (hInv : Inv ord s) (hph : s.phase i₀ = .releasing) (hhead : (s.held i₀).head? = some r₀) :
    Inv ord (applyAction ord s (.sendRel i₀ r₀)) := by
  have hr₀_mem : r₀ ∈ s.held i₀ := mem_of_head?_some hhead
  have hlink := link_of_mem_held hInv hr₀_mem
  cases hheld : s.held i₀ with
  | nil => rw [hheld] at hhead; simp at hhead
  | cons a rest =>
    rw [hheld] at hhead
    simp at hhead
    subst a
    have hlen : rest.length + 1 ≤ (ord.list i₀).length := by
      have h := hInv.held_le i₀; rw [hheld] at h; simpa using h
    obtain ⟨r₁, hr₁⟩ := exists_getElem?_of_lt (ord.list i₀) rest.length (by omega)
    have hrev := hInv.held_eq i₀
    rw [hheld, List.length_cons, reverse_take_succ (ord.list i₀) rest.length r₁ hr₁] at hrev
    have hr_eq : r₀ = r₁ := (List.cons.inj hrev).1
    have hrest_eq : rest = ((ord.list i₀).take rest.length).reverse := (List.cons.inj hrev).2
    subst r₁
    have hr₀_not_rest : r₀ ∉ rest := by
      intro hmem
      rw [hrest_eq, List.mem_reverse] at hmem
      obtain ⟨j, hjlt, hjget⟩ := mem_take_exists_getElem? (ord.list i₀) rest.length r₀ hmem
      have := nodup_getElem?_inj (ord.nodup i₀) hjget hr₁
      omega
    let s' : State n R := applyAction ord s (.sendRel i₀ r₀)
    have hs'_held : s'.held i₀ = rest := by simp [s', applyAction, hheld]
    refine ⟨?_, ?_, ?_, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
    · intro i
      by_cases hi : i = i₀
      · subst hi; rw [hs'_held]; omega
      · simpa [s', applyAction, Function.update_apply, hi] using hInv.held_le i
    · intro i
      by_cases hi : i = i₀
      · subst hi; rw [hs'_held]; exact hrest_eq
      · simpa [s', applyAction, Function.update_apply, hi] using hInv.held_eq i
    · intro i
      by_cases hi : i = i₀
      · subst hi
        simp only [PhaseOk, applyAction, Function.update_apply, ↓reduceIte, hheld, List.tail_cons]
        exact hr₁
      · have h1 : s'.phase i = s.phase i := by simp [s', applyAction, hi]
        have h2 : s'.held i = s.held i := by simp [s', applyAction, hi]
        change PhaseOk ord s' i
        simpa [PhaseOk, h1, h2] using hInv.phase_ok i
    · intro i r
      by_cases hir : i = i₀ ∧ r = r₀
      · obtain ⟨hi, hr⟩ := hir
        subst i r
        refine ⟨.relInFlight, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, hlink.2.2.2.2.1, hlink.2.2.2.2.2.1,
          hlink.2.2.2.2.2.2.1, hlink.2.2.2.2.2.2.2⟩
        · rw [hs'_held]; exact hr₀_not_rest
        · rintro ⟨m', hm', _⟩; simp [applyAction] at hm'
        · simp [applyAction]
        · simp [applyAction]
      · obtain ⟨p, hp⟩ := hInv.link i r
        refine ⟨p, ?_⟩
        change LinkHolds ord s' i r p
        have hc2m : s'.c2m i r = s.c2m i r := by
          simp only [s', applyAction]
          apply update2_of_ne; tauto
        by_cases hi : i = i₀
        · subst hi
          have hrne : r ≠ r₀ := fun heq => hir ⟨rfl, heq⟩
          have hmem : r ∈ s'.held i ↔ r ∈ s.held i := by
            rw [hs'_held, hheld]; simp [hrne]
          have hw1 : ¬ WaitingFor ord s i r := by
            rintro ⟨m', hm', _⟩; rw [hph] at hm'; cases hm'
          have hw2 : ¬ WaitingFor ord s' i r := by
            rintro ⟨m', hm', _⟩; simp [s', applyAction] at hm'
          have ha1 : s.phase i ≠ .waitAck r := by rw [hph]; intro h; cases h
          have ha2 : s'.phase i ≠ .waitAck r := by
            simp [s', applyAction, hrne.symm]
          cases p <;>
            simp only [LinkHolds, hmem, hw1, hw2, ha1, ha2, hc2m] at hp ⊢ <;>
            tauto
        · have hph' : s'.phase i = s.phase i := by simp [s', applyAction, hi]
          have hhd' : s'.held i = s.held i := by simp [s', applyAction, hi]
          have hw : WaitingFor ord s' i r ↔ WaitingFor ord s i r := by simp [WaitingFor, hph']
          cases p <;> simp only [LinkHolds, hph', hhd', hc2m, hw] at hp ⊢ <;> exact hp

private theorem step_inv_recvRel {s : State n R} {r₀ : R} {i₀ : Fin n}
    (hInv : Inv ord s) (hrel : s.c2m i₀ r₀ = some .rel)
    (hhead : (s.mgrQueue r₀).head? = some i₀) :
    Inv ord (applyAction ord s (.recvRel r₀ i₀)) := by
  have hlink := link_of_c2m_rel hInv hrel
  cases hq : s.mgrQueue r₀ with
  | nil => rw [hq] at hhead; simp at hhead
  | cons a tail =>
    rw [hq] at hhead
    simp at hhead
    subst a
    have hnd0 := hInv.queue_nodup r₀
    rw [hq, List.nodup_cons] at hnd0
    let s' : State n R := applyAction ord s (.recvRel r₀ i₀)
    have hq' : s'.mgrQueue r₀ = tail := by simp [s', applyAction, hq]
    refine ⟨hInv.held_le, hInv.held_eq, hInv.phase_ok, ?_, ?_, ?_⟩
    · intro r
      by_cases hr : r = r₀
      · subst hr; rw [hq']; exact hnd0.2
      · simpa [s', applyAction, Function.update_apply, hr] using hInv.queue_nodup r
    · intro r hg
      by_cases hr : r = r₀
      · subst hr; simp [applyAction] at hg
      · have : s.mgrGranted r = true := by
          simpa [s', applyAction, Function.update_apply, hr] using hg
        simpa [s', applyAction, Function.update_apply, hr] using hInv.granted_ne_nil r this
    · intro i r
      by_cases hir : i = i₀ ∧ r = r₀
      · obtain ⟨hi, hr⟩ := hir
        subst i r
        refine ⟨.ackPending, ?_⟩
        refine ⟨hlink.1, hlink.2.1, hlink.2.2.1, ?_, hlink.2.2.2.2.1, ?_, ?_⟩
        · simp [applyAction]
        · rw [hq']; exact hnd0.1
        · simp [applyAction]
      · obtain ⟨p, hp⟩ := hInv.link i r
        refine ⟨p, ?_⟩
        change LinkHolds ord s' i r p
        have hc2m : s'.c2m i r = s.c2m i r := by
          simp only [s', applyAction]; apply update2_of_ne; tauto
        have hackp : s'.mgrAckPending r i = s.mgrAckPending r i := by
          simp only [s', applyAction]; apply update2_of_ne; tauto
        by_cases hr : r = r₀
        · subst hr
          have hine : i ≠ i₀ := fun heq => hir ⟨heq, rfl⟩
          have hmem : i ∈ tail ↔ i ∈ s.mgrQueue r := by rw [hq]; simp [hine]
          have hnotHead : (s.mgrQueue r).head? ≠ some i := by
            rw [hq]; simp [hine.symm]
          have hgr' : s'.mgrGranted r = false := by simp [s', applyAction]
          cases p <;> simp only [LinkHolds, hc2m, hackp] at hp ⊢
          · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              by rw [hq', hmem]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
          · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              by rw [hq', hmem]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
          · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              by rw [hq']; exact hmem.mpr hp.2.2.2.2.2.1,
              fun _ => hgr', hp.2.2.2.2.2.2.2⟩
          · exact absurd hp.2.2.2.2.2.1 hnotHead
          · exact absurd hp.2.2.2.2.2.1 hnotHead
          · exact absurd hp.2.2.2.2.2.1 hnotHead
          · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              by rw [hq', hmem]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
          · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
              by rw [hq', hmem]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
        · have hqr : s'.mgrQueue r = s.mgrQueue r := by
            simp [s', applyAction, hr]
          have hgr : s'.mgrGranted r = s.mgrGranted r := by
            simp [s', applyAction, hr]
          cases p <;> simp only [LinkHolds, hc2m, hackp, hqr, hgr] at hp ⊢ <;>
            exact hp

private theorem step_inv_sendAck {s : State n R} {r₀ : R} {i₀ : Fin n}
    (hInv : Inv ord s) (hpending : s.mgrAckPending r₀ i₀ = true) :
    Inv ord (applyAction ord s (.sendAck r₀ i₀)) := by
  have hlink := link_of_ackPending hInv hpending
  let s' : State n R := applyAction ord s (.sendAck r₀ i₀)
  refine ⟨hInv.held_le, hInv.held_eq, hInv.phase_ok, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
  intro i r
  by_cases hir : i = i₀ ∧ r = r₀
  · obtain ⟨hi, hr⟩ := hir
    subst i r
    refine ⟨.ackInFlight, ?_⟩
    exact ⟨hlink.1, hlink.2.1, hlink.2.2.1, hlink.2.2.2.1, by simp [applyAction],
      hlink.2.2.2.2.2.1, by simp [applyAction]⟩
  · obtain ⟨p, hp⟩ := hInv.link i r
    refine ⟨p, ?_⟩
    change LinkHolds ord s' i r p
    have hackp : s'.mgrAckPending r i = s.mgrAckPending r i := by
      simp only [s', applyAction]; apply update2_of_ne; tauto
    have hm2c : s'.m2c r i = s.m2c r i := by
      simp only [s', applyAction]; apply update2_of_ne; tauto
    cases p <;> simp only [LinkHolds, hackp, hm2c] at hp ⊢ <;> exact hp

private theorem step_inv_recvAck {s : State n R} {i₀ : Fin n} {r₀ : R}
    (hInv : Inv ord s) (hph : s.phase i₀ = .waitAck r₀) (hm2c : s.m2c r₀ i₀ = some .ack) :
    Inv ord (applyAction ord s (.recvAck i₀ r₀)) := by
  have hlink := link_of_m2c_ack hInv hm2c
  let s' : State n R := applyAction ord s (.recvAck i₀ r₀)
  refine ⟨hInv.held_le, hInv.held_eq, ?_, hInv.queue_nodup, hInv.granted_ne_nil, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp [PhaseOk, applyAction]
    · have h : s'.phase i = s.phase i := by simp [s', applyAction, hi]
      change PhaseOk ord s' i
      have hh : s'.held i = s.held i := rfl
      simpa only [PhaseOk, h, hh] using hInv.phase_ok i
  · intro i r
    by_cases hir : i = i₀ ∧ r = r₀
    · obtain ⟨hi, hr⟩ := hir
      subst i r
      refine ⟨.absent, ?_⟩
      refine ⟨hlink.1, ?_, ?_, hlink.2.2.2.1, by simp [applyAction],
        hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2⟩
      · rintro ⟨m', hm', _⟩; simp [applyAction] at hm'
      · simp [applyAction]
    · obtain ⟨p, hp⟩ := hInv.link i r
      refine ⟨p, ?_⟩
      change LinkHolds ord s' i r p
      have hm2c' : s'.m2c r i = s.m2c r i := by
        simp only [s', applyAction]; apply update2_of_ne; tauto
      by_cases hi : i = i₀
      · subst hi
        have hrne : r ≠ r₀ := fun heq => hir ⟨rfl, heq⟩
        have hw1 : ¬ WaitingFor ord s i r := by
          rintro ⟨m', hm', _⟩; rw [hph] at hm'; cases hm'
        have hw2 : ¬ WaitingFor ord s' i r := by
          rintro ⟨m', hm', _⟩; simp [s', applyAction] at hm'
        have ha1 : s.phase i ≠ .waitAck r := by rw [hph]; intro h; cases h; exact hrne rfl
        have ha2 : s'.phase i ≠ .waitAck r := by simp [s', applyAction]
        cases p <;> simp only [LinkHolds] at hp ⊢ <;> simp_all [s', applyAction]
      · have hph' : s'.phase i = s.phase i := by simp [s', applyAction, hi]
        have hw : WaitingFor ord s' i r ↔ WaitingFor ord s i r := by simp [WaitingFor, hph']
        cases p <;> simp only [LinkHolds, hph', hm2c', hw] at hp ⊢ <;> exact hp

/-- Every legal step preserves `Inv`. -/
theorem step_inv {s s' : State n R} {a : Action n R}
    (hInv : Inv ord s) (hStep : Step ord s a s') : Inv ord s' := by
  rcases hStep with ⟨hEn, rfl⟩
  cases a with
  | invoke i =>
    have hpok0 := hInv.phase_ok i; simp only [PhaseOk, hEn] at hpok0
    apply step_inv_phase_only hInv
    · simp [PhaseOk, hpok0]
    · intro r; constructor
      · rintro ⟨m, hm, _⟩; simp at hm
      · rintro ⟨m, hm, _⟩; rw [hEn] at hm; cases hm
    · intro r; simp [hEn]
  | sendReq i r =>
    rcases hEn with ⟨m, hph, hget⟩
    exact step_inv_sendReq hInv hph hget
  | recvReq r i =>
    exact step_inv_recvReq hInv hEn
  | sendGrant r i =>
    exact step_inv_sendGrant hInv hEn.1 hEn.2
  | recvGrant i r =>
    rcases hEn with ⟨m, hph, hget, hm2c⟩
    exact step_inv_recvGrant hInv hph hget hm2c
  | enter i =>
    have hpok0 := hInv.phase_ok i; simp only [PhaseOk, hEn] at hpok0
    apply step_inv_phase_only hInv
    · simp [PhaseOk, hpok0.symm]
    · intro r; constructor
      · rintro ⟨m, hm, _⟩; simp at hm
      · rintro ⟨m, hm, _⟩; rw [hEn] at hm; cases hm
    · intro r; simp [hEn]
  | exit i =>
    apply step_inv_phase_only hInv
    · simp [PhaseOk]
    · intro r; constructor
      · rintro ⟨m, hm, _⟩; simp at hm
      · rintro ⟨m, hm, _⟩; rw [hEn] at hm; cases hm
    · intro r; simp [hEn]
  | sendRel i r =>
    exact step_inv_sendRel hInv hEn.1 hEn.2
  | recvRel r i =>
    exact step_inv_recvRel hInv hEn.1 hEn.2.1
  | sendAck r i =>
    exact step_inv_sendAck hInv hEn
  | recvAck i r =>
    exact step_inv_recvAck hInv hEn.1 hEn.2
  | complete i =>
    apply step_inv_phase_only hInv
    · simp [PhaseOk, hEn.2]
    · intro r; constructor
      · rintro ⟨m, hm, _⟩; simp at hm
      · rintro ⟨m, hm, _⟩; rw [hEn.1] at hm; cases hm
    · intro r; simp [hEn.1]
  | idle => exact hInv

/-- Every reachable state satisfies `Inv`. -/
theorem reachable_inv {s : State n R} (hReach : Reachable ord s) : Inv ord s := by
  induction hReach with
  | init => exact inv_init
  | step _ hStep ih => exact step_inv ih hStep

end InvariantPreservation

/-! ### 6. Universal Safety Theorems (Independent of Fairness) -/

section Safety

variable {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
variable {ord : NeedOrder needs color}

/-- No two distinct clients can simultaneously hold the same resource. -/
theorem held_exclusive {s : State n R} (hReach : Reachable ord s)
    {i j : Fin n} {r : R} (hi : r ∈ s.held i) (hj : r ∈ s.held j) : i = j := by
  have hInv := reachable_inv hReach
  have h1 := (link_of_mem_held hInv hi).2.2.2.2.2.1
  have h2 := (link_of_mem_held hInv hj).2.2.2.2.2.1
  rw [h1] at h2
  exact Option.some.inj h2

/-- A client in its critical section holds every resource in its static needs, and is the
granted head of each corresponding resource manager's FIFO queue (no premature entry). -/
theorem no_premature_enter {s : State n R} (hReach : Reachable ord s)
    {i : Fin n} (hcrit : s.phase i = .critical) {r : R} (hr : r ∈ needs i) :
    r ∈ s.held i ∧ (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true := by
  have hInv := reachable_inv hReach
  have hpok := hInv.phase_ok i
  simp only [PhaseOk, hcrit] at hpok
  have hmem : r ∈ s.held i := by
    rw [hInv.held_eq i, hpok, list_take_length, List.mem_reverse]
    exact (ord.mem_iff i r).mpr hr
  have hlink := link_of_mem_held hInv hmem
  exact ⟨hmem, hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2.1⟩

/-- Mutual exclusion: two distinct clients sharing any needed resource can never be in
their critical sections simultaneously. -/
theorem mutual_exclusion {s : State n R} (hReach : Reachable ord s)
    {i j : Fin n} {r : R} (hri : r ∈ needs i) (hrj : r ∈ needs j)
    (hi : s.phase i = .critical) (hj : s.phase j = .critical) : i = j :=
  held_exclusive hReach
    (no_premature_enter hReach hi hri).1
    (no_premature_enter hReach hj hrj).1

omit [DecidableEq R] in
/-- The enter action is disabled in the critical phase. -/
theorem no_repeat_enter {s : State n R} {i : Fin n} (hcrit : s.phase i = .critical) :
    ¬ Enabled ord (.enter i) s := by
  simp [Enabled, hcrit]

/-- While a release for `(i, r)` is in flight, `r ∉ s.held i` and
`sendRel i r` is disabled. -/
theorem no_double_release {s : State n R} (hReach : Reachable ord s)
    {i : Fin n} {r : R} (hrel : s.c2m i r = some .rel) :
    r ∉ s.held i ∧ ¬ Enabled ord (.sendRel i r) s := by
  have hInv := reachable_inv hReach
  have hlink := link_of_c2m_rel hInv hrel
  refine ⟨hlink.1, ?_⟩
  intro hEn
  simp only [Enabled, hlink.2.2.1] at hEn
  cases hEn.1

/-- No non-owner release: every enabled `sendRel i r` and every in-flight release on
`c2m i r` belongs exclusively to the granted queue head `i` of manager `r`. -/
theorem no_nonowner_release {s : State n R} (hReach : Reachable ord s)
    {i : Fin n} {r : R}
    (h : Enabled ord (.sendRel i r) s ∨ s.c2m i r = some .rel) :
    (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = true := by
  have hInv := reachable_inv hReach
  rcases h with hEn | hrel
  · have hlink := link_of_mem_held hInv (mem_of_head?_some hEn.2)
    exact ⟨hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2.1⟩
  · have hlink := link_of_c2m_rel hInv hrel
    exact ⟨hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2.1⟩

/-- Flow-control mailbox safety: in every reachable state, every enabled send action finds
its target one-slot directional mailbox empty, so one-slot mailboxes never overwrite or
reorder messages. -/
theorem no_mailbox_overwrite {s : State n R} (hReach : Reachable ord s) :
    (∀ i r, Enabled ord (.sendReq i r) s → s.c2m i r = none) ∧
    (∀ r i, Enabled ord (.sendGrant r i) s → s.m2c r i = none) ∧
    (∀ i r, Enabled ord (.sendRel i r) s → s.c2m i r = none) ∧
    (∀ r i, Enabled ord (.sendAck r i) s → s.m2c r i = none) := by
  have hInv := reachable_inv hReach
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i r ⟨m, hph, hget⟩
    have hm : m = (s.held i).length := by have h := hInv.phase_ok i; simpa only [PhaseOk, hph] using h
    have hnh : r ∉ s.held i := not_mem_held_of_getElem?_at_len hInv (hm ▸ hget)
    have hnw : ¬ WaitingFor ord s i r := by rintro ⟨_, hm', _⟩; rw [hph] at hm'; cases hm'
    have hna : s.phase i ≠ .waitAck r := by rw [hph]; intro h; cases h
    exact (link_of_absent_cond hInv hnh hnw hna).2.2.2.1
  · rintro r i ⟨hh, hg⟩
    exact (link_of_head_not_granted hInv hh hg).2.2.2.2.1
  · rintro i r ⟨_, hh⟩
    exact (link_of_mem_held hInv (mem_of_head?_some hh)).2.2.2.1
  · intro r i hp
    exact (link_of_ackPending hInv hp).2.2.2.2.1

/-- FIFO prefix predicate: `p` is the exact sequence of clients ahead of `j` in queue `q`. -/
def HasPrefix {n : Nat} (q : List (Fin n)) (p : List (Fin n)) (j : Fin n) : Prop :=
  ∃ suf, q = p ++ j :: suf

/-- FIFO no-overtaking step lemma: if `h :: p'` precedes `j` in `mgrQueue r`, then any
single legal step either pops `h` via `recvRel r h` (shrinking the prefix to `p'`) or
leaves the prefix `h :: p'` ahead of `j` completely unchanged (later arrivals append at
the back and cannot overtake `j`). -/
theorem step_hasPrefix {s s' : State n R} {a : Action n R} {r : R}
    {h j : Fin n} {p' : List (Fin n)}
    (hStep : Step ord s a s') (hp : HasPrefix (s.mgrQueue r) (h :: p') j) :
    (a = .recvRel r h ∧ HasPrefix (s'.mgrQueue r) p' j) ∨
    HasPrefix (s'.mgrQueue r) (h :: p') j := by
  rcases hStep with ⟨hEn, rfl⟩
  rcases hp with ⟨suf, hq⟩
  cases a with
  | recvReq r' x =>
    by_cases hr : r' = r
    · subst hr
      right
      refine ⟨suf ++ [x], ?_⟩
      simp [applyAction, hq, List.append_assoc]
    · right
      refine ⟨suf, ?_⟩
      simp [applyAction, Ne.symm hr, hq]
  | recvRel r' x =>
    by_cases hr : r' = r
    · subst hr
      have hx : x = h := by
        have hhd := hEn.2.1
        rw [hq] at hhd
        simp at hhd
        exact hhd.symm
      subst hx
      left
      refine ⟨rfl, suf, ?_⟩
      simp [applyAction, hq]
    · right
      refine ⟨suf, ?_⟩
      simp [applyAction, Ne.symm hr, hq]
  | sendReq i r' | recvGrant i r' =>
    refine Or.inr ⟨suf, ?_⟩
    simp only [applyAction]
    split <;> exact hq
  | invoke _ | sendGrant _ _ | enter _ | exit _ | sendRel _ _
  | sendAck _ _ | recvAck _ _ | complete _ | idle =>
    exact Or.inr ⟨suf, hq⟩

end Safety

/-! ### 7. Executions, Explicit Weak Fairness, and Persistence Lemmas -/

/-- Infinite execution starting from `initState` with one legal step per index. -/
structure Execution {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} (ord : NeedOrder needs color) where
  state : Nat → State n R
  act : Nat → Action n R
  init : state 0 = initState n R
  valid : ∀ t, Step ord (state t) (act t) (state (t + 1))

theorem exec_reachable {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    (exec : Execution ord) : ∀ t, Reachable ord (exec.state t)
  | 0 => exec.init ▸ Reachable.init
  | t + 1 => Reachable.step (exec_reachable exec t) (exec.valid t)

theorem exec_inv {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    (exec : Execution ord) (t : Nat) : Inv ord (exec.state t) :=
  reachable_inv (exec_reachable exec t)

/-- Standard weak fairness for an individual action: if continuously enabled from `t₀`
onward, the action must eventually occur at some `t ≥ t₀`. -/
def WeaklyFair {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    (exec : Execution ord) (a : Action n R) : Prop :=
  ∀ t₀, (∀ t ≥ t₀, Enabled ord a (exec.state t)) → ∃ t ≥ t₀, exec.act t = a

/-- Explicit, non-circular fairness assumptions for progress:
1. Weak fairness of local client protocol actions (`sendReq`, `enter`, `sendRel`, `complete`).
2. Weak fairness of local manager protocol actions (`sendGrant`, `sendAck`).
3. Reliable delivery of persistent messages (`recvReq`, `recvGrant`, `recvRel`, `recvAck`).
4. Eventual user exit from critical sections (`exit`).

The environment may invoke when idle. Idle steps are always available. -/
structure FairExecution {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    (exec : Execution ord) : Prop where
  wf_sendReq : ∀ i r, WeaklyFair exec (.sendReq i r)
  wf_recvReq : ∀ r i, WeaklyFair exec (.recvReq r i)
  wf_sendGrant : ∀ r i, WeaklyFair exec (.sendGrant r i)
  wf_recvGrant : ∀ i r, WeaklyFair exec (.recvGrant i r)
  wf_enter : ∀ i, WeaklyFair exec (.enter i)
  wf_exit : ∀ i, WeaklyFair exec (.exit i)
  wf_sendRel : ∀ i r, WeaklyFair exec (.sendRel i r)
  wf_recvRel : ∀ r i, WeaklyFair exec (.recvRel r i)
  wf_sendAck : ∀ r i, WeaklyFair exec (.sendAck r i)
  wf_recvAck : ∀ i r, WeaklyFair exec (.recvAck i r)
  wf_complete : ∀ i, WeaklyFair exec (.complete i)

section PersistenceAndEventually

variable {n k : Nat} {R : Type} [DecidableEq R] {needs : Needs n R} {color : R → Fin k}
variable {ord : NeedOrder needs color} {exec : Execution ord}

/-- Generic liveness lemma for continuously enabled persistent actions:
if `P` holds at `t₀`, implies `Enabled a`, and is preserved by every legal step other than
`a`, then weak fairness of `a` guarantees `a` fires at some `t ≥ t₀` with `P` still holding. -/
theorem eventually_action_preserving {P : State n R → Prop} {a : Action n R} {t₀ : Nat}
    (hFair : WeaklyFair exec a)
    (hP : P (exec.state t₀))
    (hEn : ∀ s, Inv ord s → P s → Enabled ord a s)
    (hPres : ∀ s a' s', Inv ord s → Step ord s a' s' → P s → a' ≠ a → P s') :
    ∃ t ≥ t₀, P (exec.state t) ∧ exec.act t = a := by
  by_contra hno
  have hall : ∀ d, P (exec.state (t₀ + d)) := by
    intro d
    induction d with
    | zero => simpa using hP
    | succ d ih =>
      have hne : exec.act (t₀ + d) ≠ a := fun heq =>
        hno ⟨t₀ + d, Nat.le_add_right t₀ d, ih, heq⟩
      exact hPres _ _ _ (exec_inv exec (t₀ + d)) (exec.valid (t₀ + d)) ih hne
  have henAll : ∀ t ≥ t₀, Enabled ord a (exec.state t) := by
    intro t ht
    have hpt : P (exec.state t) := by
      have heq : t₀ + (t - t₀) = t := Nat.add_sub_of_le ht
      rw [← heq]
      exact hall (t - t₀)
    exact hEn _ (exec_inv exec t) hpt
  obtain ⟨t, ht, hact⟩ := hFair t₀ henAll
  have hpt : P (exec.state t) := by
    have heq : t₀ + (t - t₀) = t := Nat.add_sub_of_le ht
    rw [← heq]
    exact hall (t - t₀)
  exact hno ⟨t, ht, hpt, hact⟩

private theorem eventually_sendReq (hFair : FairExecution exec)
    {i : Fin n} {r : R} {m t₀ : Nat}
    (hph : (exec.state t₀).phase i = .acquiring m)
    (hget : (ord.list i)[m]? = some r) :
    ∃ t ≥ t₀, (exec.state (t + 1)).phase i = .waitGrant m ∧
      (exec.state (t + 1)).c2m i r = some .req := by
  have hres := eventually_action_preserving (exec := exec) (a := .sendReq i r)
    (P := fun s => s.phase i = .acquiring m) (hFair.wf_sendReq i r) hph
    (fun s _ hp => ⟨m, hp, hget⟩)
    (fun s a' s' _ hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendReq j r' =>
        by_cases hj : j = i
        · subst hj
          rcases hEn with ⟨m', hm', hget'⟩
          rw [hp] at hm'; cases hm'
          rw [hget] at hget'
          exact absurd (congrArg (Action.sendReq j) (Option.some.inj hget').symm) hne
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | recvGrant j r' =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | enter j =>
        by_cases hj : j = i
        · subst hj
          simp only [Enabled, hp] at hEn; cases hEn
          exact absurd hget (by rw [getElem?_none_of_ge _ _ (le_refl _)]; intro h; cases h)
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
        simpa [applyAction] using hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hst]; simp [applyAction, hpt]
  · rw [hst]; simp [applyAction, hpt]

private theorem eventually_recvReq (hFair : FairExecution exec)
    {i : Fin n} {r : R} {m t₀ : Nat}
    (hreq : (exec.state t₀).c2m i r = some .req)
    (hph : (exec.state t₀).phase i = .waitGrant m)
    (hget : (ord.list i)[m]? = some r) :
    ∃ t ≥ t₀, i ∈ (exec.state (t + 1)).mgrQueue r ∧
      (exec.state (t + 1)).phase i = .waitGrant m := by
  have hres := eventually_action_preserving (exec := exec) (a := .recvReq r i)
    (P := fun s => s.c2m i r = some .req ∧ s.phase i = .waitGrant m)
    (hFair.wf_recvReq r i) ⟨hreq, hph⟩
    (fun _ _ hp => hp.1)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_c2m_req hInv hp.1
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | sendReq j r' =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.2] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, update2_of_ne _ _ _ _ (Or.inl (Ne.symm hj)), Ne.symm hj, hp.1, hp.2]
      | recvReq r' j =>
        have hne' : i ≠ j ∨ r ≠ r' := by
          by_contra hnot
          push Not at hnot
          exact hne (by rw [hnot.1, hnot.2])
        exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2⟩
      | sendGrant _ _ => exact hp
      | recvGrant j r' =>
        by_cases hj : j = i
        · subst hj
          rcases hEn with ⟨m', hm', hget', hm2c⟩
          rw [hp.2] at hm'; cases hm'
          rw [hget] at hget'
          have hr' : r' = r := (Option.some.inj hget').symm
          subst hr'
          rw [hlink.2.2.2.2.1] at hm2c; cases hm2c
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | sendRel j r' =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ (Or.inl (Ne.symm hj))] using hp.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | recvRel r' j =>
        by_cases hir : i = j ∧ r = r'
        · obtain ⟨hi, hr⟩ := hir
          subst i r; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · have hne' : i ≠ j ∨ r ≠ r' := by tauto
          exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2⟩
      | sendAck _ _ => exact hp
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hst]; simp [applyAction]
  · rw [hst]; exact hpt.2

private theorem eventually_sendGrant (hFair : FairExecution exec)
    {r : R} {i : Fin n} {m t₀ : Nat}
    (hh : ((exec.state t₀).mgrQueue r).head? = some i)
    (hg : (exec.state t₀).mgrGranted r = false)
    (hph : (exec.state t₀).phase i = .waitGrant m)
    (hget : (ord.list i)[m]? = some r) :
    ∃ t ≥ t₀, (exec.state (t + 1)).m2c r i = some .grant ∧
      (exec.state (t + 1)).phase i = .waitGrant m := by
  have hres := eventually_action_preserving (exec := exec) (a := .sendGrant r i)
    (P := fun s => (s.mgrQueue r).head? = some i ∧ s.mgrGranted r = false ∧
      s.phase i = .waitGrant m)
    (hFair.wf_sendGrant r i) ⟨hh, hg, hph⟩
    (fun _ _ hp => ⟨hp.1, hp.2.1⟩)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_head_not_granted hInv hp.1 hp.2.1
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.2.2] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | recvReq r' j =>
        by_cases hr : r' = r
        · subst hr
          exact ⟨by simpa only [applyAction, Function.update_self] using
            head?_append_of_head?_some (l₂ := [j]) hp.1, hp.2.1, hp.2.2⟩
        · exact ⟨by simpa [applyAction, Function.update_apply, hr, Ne.symm hr] using hp.1, hp.2.1, hp.2.2⟩
      | sendGrant r' j =>
        by_cases hr : r' = r
        · subst hr
          simp only [Enabled, hp.1] at hEn
          have hj : j = i := (Option.some.inj hEn.1).symm
          subst hj
          exact absurd rfl hne
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hr, Ne.symm hr] using hp.2.1, hp.2.2⟩
      | recvGrant j r' =>
        by_cases hj : j = i
        · subst hj
          rcases hEn with ⟨m', hm', hget', hm2c⟩
          rw [hp.2.2] at hm'; cases hm'
          rw [hget] at hget'
          have hr' : r' = r := (Option.some.inj hget').symm
          subst hr'
          rw [hlink.2.2.2.2.1] at hm2c; cases hm2c
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn.1
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | recvRel r' j =>
        by_cases hr : r' = r
        · subst hr; simp only [Enabled, hp.2.1] at hEn; cases hEn.2.2
        · exact ⟨by simpa [applyAction, Function.update_apply, hr, Ne.symm hr] using hp.1,
            by simpa [applyAction, Function.update_apply, hr, Ne.symm hr] using hp.2.1, hp.2.2⟩
      | sendAck _ _ => exact hp
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn.1
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.2] at hEn; cases hEn.1
        · exact ⟨hp.1, hp.2.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hst]; simp [applyAction]
  · rw [hst]; exact hpt.2.2

private theorem eventually_recvGrant (hFair : FairExecution exec)
    {i : Fin n} {r : R} {m t₀ : Nat}
    (hph : (exec.state t₀).phase i = .waitGrant m)
    (hget : (ord.list i)[m]? = some r)
    (hm2c : (exec.state t₀).m2c r i = some .grant) :
    ∃ t ≥ t₀, (exec.state (t + 1)).phase i = .acquiring (m + 1) ∧
      r ∈ (exec.state (t + 1)).held i := by
  have hres := eventually_action_preserving (exec := exec) (a := .recvGrant i r)
    (P := fun s => s.phase i = .waitGrant m ∧ s.m2c r i = some .grant)
    (hFair.wf_recvGrant i r) ⟨hph, hm2c⟩
    (fun _ _ hp => ⟨m, hp.1, hget, hp.2⟩)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_m2c_grant hInv hp.2
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.1] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | recvReq _ _ => exact hp
      | sendGrant r' j =>
        by_cases hri : r = r' ∧ i = j
        · rcases hri with ⟨rfl, rfl⟩; simp only [Enabled, hlink.2.2.2.2.2.2.1] at hEn; cases hEn.2
        · have hne' : r ≠ r' ∨ i ≠ j := by tauto
          exact ⟨hp.1, by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.2⟩
      | recvGrant j r' =>
        by_cases hj : j = i
        · subst hj
          rcases hEn with ⟨m', hm', hget', _⟩
          rw [hp.1] at hm'; cases hm'
          rw [hget] at hget'
          exact absurd (congrArg (Action.recvGrant j) (Option.some.inj hget').symm) hne
        · cases hq : s.phase j <;>
            simp [applyAction, hq,
              update2_of_ne _ _ _ _ (Or.inr (Ne.symm hj)), Ne.symm hj, hp.1, hp.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | recvRel _ _ => exact hp
      | sendAck r' j =>
        by_cases hri : r = r' ∧ i = j
        · rcases hri with ⟨rfl, rfl⟩; simp only [Enabled, hlink.2.2.2.2.2.2.2] at hEn; cases hEn
        · have hne' : r ≠ r' ∨ i ≠ j := by tauto
          exact ⟨hp.1, by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.2⟩
      | recvAck j r' =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1,
            by simpa [applyAction, update2_of_ne _ _ _ _ (Or.inr (Ne.symm hj))] using hp.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hst]; simp [applyAction, hpt.1]
  · rw [hst]; simp [applyAction, hpt.1]

private theorem eventually_enter (hFair : FairExecution exec)
    {i : Fin n} {t₀ : Nat} (hph : (exec.state t₀).phase i = .acquiring (ord.list i).length) :
    ∃ t ≥ t₀, exec.act t = .enter i ∧ (exec.state (t + 1)).phase i = .critical := by
  have hres := eventually_action_preserving (exec := exec) (a := .enter i)
    (P := fun s => s.phase i = .acquiring (ord.list i).length)
    (hFair.wf_enter i) hph
    (fun _ _ hp => hp)
    (fun s a' s' _ hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendReq j r' =>
        by_cases hj : j = i
        · subst hj
          rcases hEn with ⟨m', hm', hget'⟩
          rw [hp] at hm'; cases hm'
          rw [getElem?_none_of_ge _ _ (le_refl _)] at hget'
          cases hget'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | enter j =>
        by_cases hj : j = i
        · subst hj; exact absurd rfl hne
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
        simpa [applyAction] using hp)
  obtain ⟨t, ht, _, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  exact ⟨t, ht, hact, by rw [hst]; simp [applyAction]⟩

private theorem eventually_exit (hFair : FairExecution exec)
    {i : Fin n} {t₀ : Nat} (hph : (exec.state t₀).phase i = .critical) :
    ∃ t ≥ t₀, exec.act t = .exit i ∧ (exec.state (t + 1)).phase i = .releasing := by
  have hres := eventually_action_preserving (exec := exec) (a := .exit i)
    (P := fun s => s.phase i = .critical)
    (hFair.wf_exit i) hph
    (fun _ _ hp => hp)
    (fun s a' s' _ hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | exit j =>
        by_cases hj : j = i
        · subst hj; exact absurd rfl hne
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp] at hEn; cases hEn.1
        · simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp
      | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
        simpa [applyAction] using hp)
  obtain ⟨t, ht, _, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  exact ⟨t, ht, hact, by rw [hst]; simp [applyAction]⟩

private theorem eventually_sendRel (hFair : FairExecution exec)
    {i : Fin n} {r : R} {rest : List R} {t₀ : Nat}
    (hph : (exec.state t₀).phase i = .releasing)
    (hheld : (exec.state t₀).held i = r :: rest) :
    ∃ t ≥ t₀, (exec.state (t + 1)).phase i = .waitAck r ∧
      (exec.state (t + 1)).held i = rest ∧
      (exec.state (t + 1)).c2m i r = some .rel := by
  have hres := eventually_action_preserving (exec := exec) (a := .sendRel i r)
    (P := fun s => s.phase i = .releasing ∧ s.held i = r :: rest)
    (hFair.wf_sendRel i r) ⟨hph, hheld⟩
    (fun _ _ hp => ⟨hp.1, by simp [hp.2]⟩)
    (fun s a' s' _ hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.1] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp.1] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendRel j r' =>
        by_cases hj : j = i
        · subst hj
          simp only [Enabled, hp.2] at hEn
          simp at hEn
          exact absurd (congrArg (Action.sendRel j) hEn.2.symm) hne
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; cases hEn.2
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
        exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [hst]; simp [applyAction]
  · rw [hst]; simp [applyAction, hpt.2]
  · rw [hst]; simp [applyAction]

private theorem eventually_recvRel (hFair : FairExecution exec)
    {r : R} {i : Fin n} {rest : List R} {t₀ : Nat}
    (hrel : (exec.state t₀).c2m i r = some .rel)
    (hph : (exec.state t₀).phase i = .waitAck r)
    (hheld : (exec.state t₀).held i = rest) :
    ∃ t ≥ t₀, (exec.state (t + 1)).mgrAckPending r i = true ∧
      (exec.state (t + 1)).phase i = .waitAck r ∧
      (exec.state (t + 1)).held i = rest ∧
      i ∉ (exec.state (t + 1)).mgrQueue r := by
  have hres := eventually_action_preserving (exec := exec) (a := .recvRel r i)
    (P := fun s => s.c2m i r = some .rel ∧ s.phase i = .waitAck r ∧ s.held i = rest)
    (hFair.wf_recvRel r i) ⟨hrel, hph, hheld⟩
    (fun s hInv hp => by
      have hlink := link_of_c2m_rel hInv hp.1
      exact ⟨hp.1, hlink.2.2.2.2.2.1, hlink.2.2.2.2.2.2.1⟩)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_c2m_rel hInv hp.1
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq,
              update2_of_ne _ _ _ _ (Or.inl (Ne.symm hj)), Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | recvReq r' j =>
        by_cases hir : i = j ∧ r = r'
        · obtain ⟨hi, hr⟩ := hir
          subst i r; simp only [Enabled, hp.1] at hEn; cases hEn
        · have hne' : i ≠ j ∨ r ≠ r' := by tauto
          exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | sendGrant _ _ => exact hp
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ (Or.inl (Ne.symm hj))] using hp.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | recvRel r' j =>
        have hne' : i ≠ j ∨ r ≠ r' := by
          by_contra hnot; push Not at hnot; exact hne (by rw [hnot.1, hnot.2])
        exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | sendAck _ _ => exact hp
      | recvAck j r' =>
        by_cases hj : j = i
        · subst hj
          simp only [Enabled, hp.2.1] at hEn
          cases hEn.1
          simp only [hlink.2.2.2.2.1] at hEn; cases hEn.2
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  have hackp : (exec.state (t + 1)).mgrAckPending r i = true := by rw [hst]; simp [applyAction]
  have hnotq : i ∉ (exec.state (t + 1)).mgrQueue r :=
    (link_of_ackPending (exec_inv exec (t + 1)) hackp).2.2.2.2.2.1
  refine ⟨t, ht, hackp, ?_, ?_, hnotq⟩
  · rw [hst]; exact hpt.2.1
  · rw [hst]; exact hpt.2.2

private theorem eventually_sendAck (hFair : FairExecution exec)
    {r : R} {i : Fin n} {rest : List R} {t₀ : Nat}
    (hpending : (exec.state t₀).mgrAckPending r i = true)
    (hph : (exec.state t₀).phase i = .waitAck r)
    (hheld : (exec.state t₀).held i = rest) :
    ∃ t ≥ t₀, (exec.state (t + 1)).m2c r i = some .ack ∧
      (exec.state (t + 1)).phase i = .waitAck r ∧
      (exec.state (t + 1)).held i = rest := by
  have hres := eventually_action_preserving (exec := exec) (a := .sendAck r i)
    (P := fun s => s.mgrAckPending r i = true ∧ s.phase i = .waitAck r ∧ s.held i = rest)
    (hFair.wf_sendAck r i) ⟨hpending, hph, hheld⟩
    (fun _ _ hp => hp.1)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_ackPending hInv hp.1
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | recvReq _ _ => exact hp
      | sendGrant _ _ => exact hp
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | recvRel r' j =>
        by_cases hri : r = r' ∧ i = j
        · rcases hri with ⟨rfl, rfl⟩; simp only [Enabled, hlink.2.2.2.1] at hEn; cases hEn.1
        · have hne' : r ≠ r' ∨ i ≠ j := by tauto
          exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | sendAck r' j =>
        have hne' : r ≠ r' ∨ i ≠ j := by
          by_contra hnot; push Not at hnot; exact hne (by rw [hnot.1, hnot.2])
        exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | recvAck j r' =>
        by_cases hj : j = i
        · subst hj
          simp only [Enabled, hp.2.1] at hEn
          cases hEn.1
          simp only [hlink.2.2.2.2.1] at hEn; cases hEn.2
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [hst]; simp [applyAction]
  · rw [hst]; exact hpt.2.1
  · rw [hst]; exact hpt.2.2

private theorem eventually_recvAck (hFair : FairExecution exec)
    {i : Fin n} {r : R} {rest : List R} {t₀ : Nat}
    (hm2c : (exec.state t₀).m2c r i = some .ack)
    (hph : (exec.state t₀).phase i = .waitAck r)
    (hheld : (exec.state t₀).held i = rest) :
    ∃ t ≥ t₀, (exec.state (t + 1)).phase i = .releasing ∧
      (exec.state (t + 1)).held i = rest := by
  have hres := eventually_action_preserving (exec := exec) (a := .recvAck i r)
    (P := fun s => s.m2c r i = some .ack ∧ s.phase i = .waitAck r ∧ s.held i = rest)
    (hFair.wf_recvAck i r) ⟨hm2c, hph, hheld⟩
    (fun _ _ hp => ⟨hp.2.1, hp.1⟩)
    (fun s a' s' hInv hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      have hlink := link_of_m2c_ack hInv hp.1
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq, Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | recvReq _ _ => exact hp
      | sendGrant r' j =>
        by_cases hri : r = r' ∧ i = j
        · rcases hri with ⟨rfl, rfl⟩
          exact absurd (mem_of_head?_some hEn.1) hlink.2.2.2.2.2.1
        · have hne' : r ≠ r' ∨ i ≠ j := by tauto
          exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp.2.1] at hm'; cases hm'
        · cases hq : s.phase j <;>
            simp [applyAction, hq,
              update2_of_ne _ _ _ _ (Or.inr (Ne.symm hj)), Ne.symm hj, hp.1, hp.2.1, hp.2.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.2⟩
      | recvRel _ _ => exact hp
      | sendAck r' j =>
        by_cases hri : r = r' ∧ i = j
        · rcases hri with ⟨rfl, rfl⟩; simp only [Enabled, hlink.2.2.2.2.2.2] at hEn; cases hEn
        · have hne' : r ≠ r' ∨ i ≠ j := by tauto
          exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ hne'] using hp.1, hp.2.1, hp.2.2⟩
      | recvAck j r' =>
        by_cases hj : j = i
        · subst hj
          simp only [Enabled, hp.2.1] at hEn
          cases hEn.1
          exact absurd rfl hne
        · exact ⟨by simpa [applyAction, update2_of_ne _ _ _ _ (Or.inr (Ne.symm hj))] using hp.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2.1] at hEn; cases hEn.1
        · exact ⟨hp.1, by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2.1, hp.2.2⟩
      | idle => exact hp)
  obtain ⟨t, ht, hpt, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hst]; simp [applyAction]
  · rw [hst]; exact hpt.2.2

private theorem eventually_complete (hFair : FairExecution exec)
    {i : Fin n} {t₀ : Nat}
    (hph : (exec.state t₀).phase i = .releasing)
    (hheld : (exec.state t₀).held i = []) :
    ∃ t ≥ t₀, exec.act t = .complete i ∧ (exec.state (t + 1)).phase i = .idle := by
  have hres := eventually_action_preserving (exec := exec) (a := .complete i)
    (P := fun s => s.phase i = .releasing ∧ s.held i = [])
    (hFair.wf_complete i) ⟨hph, hheld⟩
    (fun _ _ hp => hp)
    (fun s a' s' _ hStep hp hne => by
      rcases hStep with ⟨hEn, rfl⟩
      cases a' with
      | invoke j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendReq j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _⟩; rw [hp.1] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | recvGrant j _ =>
        by_cases hj : j = i
        · subst hj; rcases hEn with ⟨_, hm', _, _⟩; rw [hp.1] at hm'; cases hm'
        · cases hq : s.phase j <;> simp [applyAction, hq, Ne.symm hj, hp.1, hp.2]
      | enter j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | exit j =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | sendRel j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.2] at hEn; simp at hEn
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1,
            by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.2⟩
      | recvAck j _ =>
        by_cases hj : j = i
        · subst hj; simp only [Enabled, hp.1] at hEn; cases hEn.1
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | complete j =>
        by_cases hj : j = i
        · subst hj; exact absurd rfl hne
        · exact ⟨by simpa [applyAction, Function.update_apply, hj, Ne.symm hj] using hp.1, hp.2⟩
      | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
        exact hp)
  obtain ⟨t, ht, _, hact⟩ := hres
  have hst := (exec.valid t).2
  rw [hact] at hst
  exact ⟨t, ht, hact, by rw [hst]; simp [applyAction]⟩

/-! ### 8. Eventual Cleanup, FIFO Predecessor Shrinking, and Color-Induction Liveness -/

private theorem eventually_releasing_of_waitAck (hFair : FairExecution exec)
    {i : Fin n} {r : R} {rest : List R} {t₀ : Nat}
    (hph : (exec.state t₀).phase i = .waitAck r)
    (hheld : (exec.state t₀).held i = rest) :
    ∃ t ≥ t₀, (exec.state t).phase i = .releasing ∧ (exec.state t).held i = rest := by
  obtain ⟨p, hp⟩ := (exec_inv exec t₀).link i r
  cases p with
  | absent | reqInFlight | queued | grantInFlight | held =>
    simp [LinkHolds] at hp
    exact absurd hph hp.2.2.1
  | relInFlight =>
    obtain ⟨t₁, ht₁, hp1, hph1, hhd1, _⟩ := eventually_recvRel hFair hp.2.2.2.1 hph hheld
    obtain ⟨t₂, ht₂, hm2, hph2, hhd2⟩ := eventually_sendAck hFair hp1 hph1 hhd1
    obtain ⟨t₃, ht₃, hph3, hhd3⟩ := eventually_recvAck hFair hm2 hph2 hhd2
    exact ⟨t₃ + 1, by omega, hph3, hhd3⟩
  | ackPending =>
    obtain ⟨t₂, ht₂, hm2, hph2, hhd2⟩ := eventually_sendAck hFair hp.2.2.2.2.2.2 hph hheld
    obtain ⟨t₃, ht₃, hph3, hhd3⟩ := eventually_recvAck hFair hm2 hph2 hhd2
    exact ⟨t₃ + 1, by omega, hph3, hhd3⟩
  | ackInFlight =>
    obtain ⟨t₃, ht₃, hph3, hhd3⟩ := eventually_recvAck hFair hp.2.2.2.2.1 hph hheld
    exact ⟨t₃ + 1, by omega, hph3, hhd3⟩

private theorem eventually_complete_of_releasing (hFair : FairExecution exec) {i : Fin n} :
    ∀ (len : Nat) (t₀ : Nat),
      (exec.state t₀).phase i = .releasing →
      ((exec.state t₀).held i).length = len →
      ∃ t ≥ t₀, exec.act t = .complete i ∧ (exec.state (t + 1)).phase i = .idle
  | 0, t₀, hph, hlen => by
    have hnil : (exec.state t₀).held i = [] := List.eq_nil_of_length_eq_zero hlen
    exact eventually_complete hFair hph hnil
  | len + 1, t₀, hph, hlen => by
    cases hheld : (exec.state t₀).held i with
    | nil => rw [hheld] at hlen; simp at hlen
    | cons r rest =>
      rw [hheld] at hlen
      have hrestLen : rest.length = len := Nat.succ.inj hlen
      obtain ⟨t₁, ht₁, hph1, hhd1, _⟩ := eventually_sendRel hFair hph hheld
      obtain ⟨t₂, ht₂, hph2, hhd2⟩ := eventually_releasing_of_waitAck hFair hph1 hhd1
      obtain ⟨t₃, ht₃, hact, hidle⟩ :=
        eventually_complete_of_releasing hFair len t₂ hph2 (by rw [hhd2]; exact hrestLen)
      exact ⟨t₃, by omega, hact, hidle⟩

private theorem eventually_idle_of_releasing (hFair : FairExecution exec)
    {i : Fin n} {t₀ : Nat} (hph : (exec.state t₀).phase i = .releasing) :
    ∃ t ≥ t₀, (exec.state t).phase i = .idle := by
  obtain ⟨t₁, ht₁, _, hidle⟩ :=
    eventually_complete_of_releasing hFair ((exec.state t₀).held i).length t₀ hph rfl
  exact ⟨t₁ + 1, by omega, hidle⟩

private theorem step_waitGrant_preserved_of_not_head {s s' : State n R} {a : Action n R}
    {j : Fin n} {r : R} {m : Nat}
    (hInv : Inv ord s) (hStep : Step ord s a s')
    (hph : s.phase j = .waitGrant m) (hget : (ord.list j)[m]? = some r)
    (hnotHead : (s.mgrQueue r).head? ≠ some j) :
    s'.phase j = .waitGrant m := by
  rcases hStep with ⟨hEn, rfl⟩
  cases a with
  | invoke x =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | sendReq x _ =>
    by_cases hx : x = j
    · subst hx; rcases hEn with ⟨_, hm', _⟩; rw [hph] at hm'; cases hm'
    · cases hq : s.phase x <;> simp [applyAction, hq, Ne.symm hx, hph]
  | recvGrant x r' =>
    by_cases hx : x = j
    · subst hx
      rcases hEn with ⟨m', hm', hget', hm2c⟩
      rw [hph] at hm'; cases hm'
      rw [hget] at hget'
      have hr' : r' = r := (Option.some.inj hget').symm
      subst hr'
      have hlink := link_of_m2c_grant hInv hm2c
      exact absurd hlink.2.2.2.2.2.1 hnotHead
    · cases hq : s.phase x <;> simp [applyAction, hq, Ne.symm hx, hph]
  | enter x =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | exit x =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | sendRel x _ =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn.1
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | recvAck x _ =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn.1
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | complete x =>
    by_cases hx : x = j
    · subst hx; simp only [Enabled, hph] at hEn; cases hEn.1
    · simpa [applyAction, Function.update_apply, Ne.symm hx] using hph
  | recvReq _ _ | sendGrant _ _ | recvRel _ _ | sendAck _ _ | idle =>
    simpa [applyAction] using hph

/-- FIFO predecessor shrinking: if `h :: p'` precedes `j` in `mgrQueue r` while `j` waits
for `r`, and `h` eventually leaves `mgrQueue r`, then at some intermediate time `t₁ ≥ t`
the prefix ahead of `j` strictly shrinks to `p'` while `j` remains waiting for `r`. -/
private theorem eventually_prefix_shrink
    {r : R} {h j : Fin n} {p' : List (Fin n)} {m : Nat} :
    ∀ (δ t : Nat),
      HasPrefix ((exec.state t).mgrQueue r) (h :: p') j →
      (exec.state t).phase j = .waitGrant m →
      (ord.list j)[m]? = some r →
      h ∉ (exec.state (t + δ)).mgrQueue r →
      ∃ t₁ ≥ t, HasPrefix ((exec.state t₁).mgrQueue r) p' j ∧
        (exec.state t₁).phase j = .waitGrant m
  | 0, t, hp, _, _, hnot => by
    rcases hp with ⟨suf, hq⟩
    simp [hq] at hnot
  | δ + 1, t, hp, hph, hget, hnot => by
    have hInv := exec_inv exec t
    rcases hp with ⟨suf, hq⟩
    have hnd := hInv.queue_nodup r
    rw [hq] at hnd
    change (h :: (p' ++ j :: suf)).Nodup at hnd
    rw [List.nodup_cons] at hnd
    have hne : h ≠ j := fun heq => hnd.1 (by subst heq; simp)
    have hnotHead : ((exec.state t).mgrQueue r).head? ≠ some j := by
      rw [hq]; simp [hne]
    have hph1 : (exec.state (t + 1)).phase j = .waitGrant m :=
      step_waitGrant_preserved_of_not_head hInv (exec.valid t) hph hget hnotHead
    rcases step_hasPrefix (exec.valid t) ⟨suf, hq⟩ with ⟨_, hshrink⟩ | hkeep
    · exact ⟨t + 1, Nat.le_succ t, hshrink, hph1⟩
    · have hnot' : h ∉ (exec.state ((t + 1) + δ)).mgrQueue r := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnot
      obtain ⟨t₁, ht₁, hsh, hph'⟩ :=
        eventually_prefix_shrink δ (t + 1) hkeep hph1 hget hnot'
      exact ⟨t₁, by omega, hsh, hph'⟩

/-- Generic acquisition-completion lemma: assuming any queued request for a resource
satisfying `P_res` eventually completes its grant, a client in `.acquiring m` whose
remaining needed resources all satisfy `P_res` eventually reaches `.acquiring len`. -/
private theorem eventually_acquiring_end (hFair : FairExecution exec)
    {P_res : R → Prop}
    (hQueueWait : ∀ r', P_res r' → ∀ (j : Fin n) (m t : Nat),
      j ∈ (exec.state t).mgrQueue r' →
      (exec.state t).phase j = .waitGrant m →
      (ord.list j)[m]? = some r' →
      ∃ t' ≥ t, (exec.state t').phase j = .acquiring (m + 1))
    {i : Fin n} :
    ∀ (rem m t₀ : Nat),
      m + rem = (ord.list i).length →
      (exec.state t₀).phase i = .acquiring m →
      (∀ idx ≥ m, ∀ r', (ord.list i)[idx]? = some r' → P_res r') →
      ∃ t ≥ t₀, (exec.state t).phase i = .acquiring (ord.list i).length
  | 0, m, t₀, hlen, hph, _ => by
    have hm : m = (ord.list i).length := by omega
    subst hm
    exact ⟨t₀, le_refl t₀, hph⟩
  | rem + 1, m, t₀, hlen, hph, hP => by
    obtain ⟨r', hr'⟩ := exists_getElem?_of_lt (ord.list i) m (by omega)
    obtain ⟨t₁, ht₁, hph1, hreq1⟩ := eventually_sendReq hFair hph hr'
    obtain ⟨t₂, ht₂, hmem2, hph2⟩ := eventually_recvReq hFair hreq1 hph1 hr'
    obtain ⟨t₃, ht₃, hph3⟩ := hQueueWait r' (hP m (le_refl m) r' hr') i m (t₂ + 1) hmem2 hph2 hr'
    obtain ⟨t₄, ht₄, hph4⟩ :=
      eventually_acquiring_end hFair hQueueWait rem (m + 1) t₃ (by omega) hph3
        (fun idx hidx r'' hr'' => hP idx (by omega) r'' hr'')
    exact ⟨t₄, by omega, hph4⟩

/-- Well-founded induction on remaining colors `k - (color r).val`:
1. Every queue head of `r` eventually clears `r` (its subsequent acquisitions strictly
   increase color, and cleanup is finite).
2. Every client queued at `r` eventually shrinks its FIFO predecessor rank to `0` and
   receives and consumes its grant for `r`. -/
private theorem color_induction (hFair : FairExecution exec) :
    ∀ d : Nat,
      (∀ r : R, k - (color r).val ≤ d →
        ∀ (i : Fin n) (t : Nat),
          ((exec.state t).mgrQueue r).head? = some i →
          ∃ t' ≥ t, i ∉ (exec.state t').mgrQueue r) ∧
      (∀ r : R, k - (color r).val ≤ d →
        ∀ (j : Fin n) (m t : Nat),
          j ∈ (exec.state t).mgrQueue r →
          (exec.state t).phase j = .waitGrant m →
          (ord.list j)[m]? = some r →
          ∃ t' ≥ t, (exec.state t').phase j = .acquiring (m + 1))
  | 0 => by
    constructor
    · intro r hr; have := (color r).isLt; omega
    · intro r hr; have := (color r).isLt; omega
  | d + 1 => by
    have ih := color_induction hFair d
    have hHeadClears :
        ∀ r : R, k - (color r).val ≤ d + 1 →
        ∀ (i : Fin n) (t : Nat),
          ((exec.state t).mgrQueue r).head? = some i →
          ∃ t' ≥ t, i ∉ (exec.state t').mgrQueue r := by
      intro r hr i t hh
      -- Helper: once `r ∈ (exec.state t₁).held i`, client `i` eventually reaches `.idle`
      -- (and hence leaves `mgrQueue r`).
      have hClearsOfHeld : ∀ t₁ ≥ t, r ∈ (exec.state t₁).held i →
          ∃ t' ≥ t, i ∉ (exec.state t').mgrQueue r := by
        intro t₁ ht₁ hmem
        have hInv1 := exec_inv exec t₁
        have hHigh : ∀ idx ≥ ((exec.state t₁).held i).length, ∀ r',
            (ord.list i)[idx]? = some r' → k - (color r').val ≤ d := by
          intro idx hidx r' hr'
          have hcol : (color r).val < (color r').val := held_mem_lt_color hInv1 hmem hidx hr'
          have hl1 := (color r).isLt
          have hl2 := (color r').isLt
          omega
        have hClearOfIdle : ∀ t₂ ≥ t₁, (exec.state t₂).phase i = .idle →
            ∃ t' ≥ t, i ∉ (exec.state t').mgrQueue r := by
          intro t₂ ht₂ hidle
          exact ⟨t₂, by omega, (idle_link_absent (exec_inv exec t₂) hidle r).2.2.2.2.2.1⟩
        have hClearOfAcq : ∀ (m : Nat) (t₂ : Nat), t₂ ≥ t₁ →
            (exec.state t₂).phase i = .acquiring m →
            ((exec.state t₁).held i).length ≤ m →
            m ≤ (ord.list i).length →
            ∃ t' ≥ t, i ∉ (exec.state t').mgrQueue r := by
          intro m t₂ ht₂ hph2 hm1 hm2
          obtain ⟨t₃, ht₃, hph3⟩ :=
            eventually_acquiring_end hFair (P_res := fun r' => k - (color r').val ≤ d)
              ih.2 ((ord.list i).length - m) m t₂ (by omega) hph2
              (fun idx hidx r' hr' => hHigh idx (by omega) r' hr')
          obtain ⟨t₄, ht₄, _, hcrit⟩ := eventually_enter hFair hph3
          obtain ⟨t₅, ht₅, _, hrel⟩ := eventually_exit hFair hcrit
          obtain ⟨t₆, ht₆, hidle⟩ := eventually_idle_of_releasing hFair hrel
          exact hClearOfIdle t₆ (by omega) hidle
        have hpok1 := hInv1.phase_ok i
        cases hph1 : (exec.state t₁).phase i with
        | idle =>
          simp only [PhaseOk, hph1] at hpok1
          rw [hpok1] at hmem
          cases hmem
        | acquiring m =>
          simp only [PhaseOk, hph1] at hpok1
          exact hClearOfAcq m t₁ (le_refl t₁) hph1 (by omega) (by rw [hpok1]; exact hInv1.held_le i)
        | waitGrant m =>
          simp only [PhaseOk, hph1] at hpok1
          rcases hpok1 with ⟨hm_len, hm_lt⟩
          obtain ⟨r', hr'⟩ := exists_getElem?_of_lt (ord.list i) m hm_lt
          have hr'd : k - (color r').val ≤ d := hHigh m (by omega) r' hr'
          obtain ⟨p', hp'⟩ := hInv1.link i r'
          have hwf' : WaitingFor ord (exec.state t₁) i r' := ⟨m, hph1, hr'⟩
          cases p' with
          | absent | held | relInFlight | ackPending | ackInFlight =>
            simp only [LinkHolds] at hp'
            exact absurd hwf' hp'.2.1
          | reqInFlight =>
            obtain ⟨t₂, ht₂, hq2, hph2⟩ := eventually_recvReq hFair hp'.2.2.2.1 hph1 hr'
            obtain ⟨t₃, ht₃, hph3⟩ := ih.2 r' hr'd i m (t₂ + 1) hq2 hph2 hr'
            exact hClearOfAcq (m + 1) t₃ (by omega) hph3 (by omega) (by omega)
          | queued =>
            obtain ⟨t₃, ht₃, hph3⟩ := ih.2 r' hr'd i m t₁ hp'.2.2.2.2.2.1 hph1 hr'
            exact hClearOfAcq (m + 1) t₃ (by omega) hph3 (by omega) (by omega)
          | grantInFlight =>
            have hq1 : i ∈ (exec.state t₁).mgrQueue r' := mem_of_head?_some hp'.2.2.2.2.2.1
            obtain ⟨t₃, ht₃, hph3⟩ := ih.2 r' hr'd i m t₁ hq1 hph1 hr'
            exact hClearOfAcq (m + 1) t₃ (by omega) hph3 (by omega) (by omega)
        | critical =>
          obtain ⟨t₂, ht₂, _, hrel⟩ := eventually_exit hFair hph1
          obtain ⟨t₃, ht₃, hidle⟩ := eventually_idle_of_releasing hFair hrel
          exact hClearOfIdle t₃ (by omega) hidle
        | releasing =>
          obtain ⟨t₂, ht₂, hidle⟩ := eventually_idle_of_releasing hFair hph1
          exact hClearOfIdle t₂ (by omega) hidle
        | waitAck r₀ =>
          obtain ⟨t₂, ht₂, hrel, _⟩ := eventually_releasing_of_waitAck hFair hph1 rfl
          obtain ⟨t₃, ht₃, hidle⟩ := eventually_idle_of_releasing hFair hrel
          exact hClearOfIdle t₃ (by omega) hidle
      -- Dispatch on the current `LinkPhase` of `(i, r)` when `i` is head of `mgrQueue r`.
      obtain ⟨p, hp⟩ := (exec_inv exec t).link i r
      have hmemq : i ∈ (exec.state t).mgrQueue r := mem_of_head?_some hh
      cases p with
      | absent | reqInFlight | ackPending | ackInFlight =>
        simp [LinkHolds] at hp
        exact absurd hmemq hp.2.2.2.2.2.1
      | queued =>
        rcases hp.2.1 with ⟨m, hph, hget⟩
        have hng : (exec.state t).mgrGranted r = false := hp.2.2.2.2.2.2.1 hh
        obtain ⟨t₁, ht₁, hgr1, hph1⟩ := eventually_sendGrant hFair hh hng hph hget
        obtain ⟨t₂, ht₂, _, hheld2⟩ := eventually_recvGrant hFair hph1 hget hgr1
        exact hClearsOfHeld (t₂ + 1) (by omega) hheld2
      | grantInFlight =>
        rcases hp.2.1 with ⟨m, hph, hget⟩
        obtain ⟨t₂, ht₂, _, hheld2⟩ := eventually_recvGrant hFair hph hget hp.2.2.2.2.1
        exact hClearsOfHeld (t₂ + 1) (by omega) hheld2
      | held =>
        exact hClearsOfHeld t (le_refl t) hp.1
      | relInFlight =>
        obtain ⟨t₁, ht₁, _, _, _, hnotq⟩ :=
          eventually_recvRel hFair hp.2.2.2.1 hp.2.2.1 rfl
        exact ⟨t₁ + 1, by omega, hnotq⟩
    refine ⟨hHeadClears, ?_⟩
    -- Prove Part 2 for `r` using `hHeadClears` and induction on FIFO queue rank.
    intro r hr j m t hmem hph hget
    obtain ⟨p, suf, hq⟩ := mem_iff_exists_append.mp hmem
    have hRank : ∀ (rank : Nat) (p : List (Fin n)) (t₀ : Nat),
        p.length = rank →
        HasPrefix ((exec.state t₀).mgrQueue r) p j →
        (exec.state t₀).phase j = .waitGrant m →
        ∃ t' ≥ t₀, (exec.state t').phase j = .acquiring (m + 1) := by
      intro rank
      induction rank with
      | zero =>
        intro p t₀ hlen hp hph0
        have hpNil : p = [] := List.eq_nil_of_length_eq_zero hlen
        subst hpNil
        rcases hp with ⟨s₀, hq0⟩
        have hhead : ((exec.state t₀).mgrQueue r).head? = some j := by simp [hq0]
        obtain ⟨lp, hlp⟩ := (exec_inv exec t₀).link j r
        have hwf0 : WaitingFor ord (exec.state t₀) j r := ⟨m, hph0, hget⟩
        have hmq0 : j ∈ (exec.state t₀).mgrQueue r := mem_of_head?_some hhead
        cases lp with
        | absent | held | relInFlight | ackPending | ackInFlight =>
          simp only [LinkHolds] at hlp
          exact absurd hwf0 hlp.2.1
        | reqInFlight =>
          simp [LinkHolds] at hlp
          exact absurd hmq0 hlp.2.2.2.2.2.1
        | queued =>
          have hng := hlp.2.2.2.2.2.2.1 hhead
          obtain ⟨t₁, ht₁, hgr1, hph1⟩ := eventually_sendGrant hFair hhead hng hph0 hget
          obtain ⟨t₂, ht₂, hph2, _⟩ := eventually_recvGrant hFair hph1 hget hgr1
          exact ⟨t₂ + 1, by omega, hph2⟩
        | grantInFlight =>
          obtain ⟨t₂, ht₂, hph2, _⟩ := eventually_recvGrant hFair hph0 hget hlp.2.2.2.2.1
          exact ⟨t₂ + 1, by omega, hph2⟩
      | succ rank ihRank =>
        intro p t₀ hlen hp hph0
        cases p with
        | nil => simp at hlen
        | cons h p' =>
          have hplen : p'.length = rank := Nat.succ.inj hlen
          rcases hp with ⟨s₀, hq0⟩
          have hhead : ((exec.state t₀).mgrQueue r).head? = some h := by simp [hq0]
          obtain ⟨t', ht', hnot⟩ := hHeadClears r hr h t₀ hhead
          have hnot' : h ∉ (exec.state (t₀ + (t' - t₀))).mgrQueue r := by
            rwa [Nat.add_sub_of_le ht']
          obtain ⟨t₁, ht₁, hshrink, hph1⟩ :=
            eventually_prefix_shrink (t' - t₀) t₀ ⟨s₀, hq0⟩ hph0 hget hnot'
          obtain ⟨t₂, ht₂, hph2⟩ := ihRank p' t₁ hplen hshrink hph1
          exact ⟨t₂, by omega, hph2⟩
    exact hRank p.length p t rfl ⟨suf, hq⟩ hph

/-- **Progress Theorem 1 (Eventual Entry / Lockout-Freedom)**:
In every fair execution, every actual `invoke i` action at time `t` is eventually followed
by an actual `enter i` action at some `t' > t`, transitioning client `i` into `.critical`. -/
theorem eventual_entry_of_invoke (hFair : FairExecution exec)
    {i : Fin n} {t : Nat} (hinv : exec.act t = .invoke i) :
    ∃ t' > t, exec.act t' = .enter i ∧ (exec.state (t' + 1)).phase i = .critical := by
  have hst := (exec.valid t).2
  rw [hinv] at hst
  have hph1 : (exec.state (t + 1)).phase i = .acquiring 0 := by
    rw [hst]; simp [applyAction]
  have hAll := (color_induction hFair k).2
  have hQueueAll : ∀ r', True → ∀ (j : Fin n) (m t₀ : Nat),
      j ∈ (exec.state t₀).mgrQueue r' →
      (exec.state t₀).phase j = .waitGrant m →
      (ord.list j)[m]? = some r' →
      ∃ t' ≥ t₀, (exec.state t').phase j = .acquiring (m + 1) := by
    intro r' _
    exact hAll r' (Nat.sub_le k (color r').val)
  obtain ⟨t₁, ht₁, hphEnd⟩ :=
    eventually_acquiring_end hFair hQueueAll (ord.list i).length 0 (t + 1)
      (Nat.zero_add _) hph1 (fun _ _ _ _ => trivial)
  obtain ⟨t₂, ht₂, hact, hcrit⟩ := eventually_enter hFair hphEnd
  exact ⟨t₂, by omega, hact, hcrit⟩

/-- **Progress Theorem 2 (Eventual Observable Cleanup)**:
In every fair execution, every actual `exit i` action at time `t` is eventually followed
by an actual `complete i` action at some `t' > t`, leaving client `i` completely cleaned
up across all endpoints and mailboxes (`idle`, `held = []`, out of every manager queue,
and all mailboxes and pending acks for `i` cleared). -/
theorem eventual_cleanup_of_exit (hFair : FairExecution exec)
    {i : Fin n} {t : Nat} (hexit : exec.act t = .exit i) :
    ∃ t' > t, exec.act t' = .complete i ∧
      (exec.state (t' + 1)).phase i = .idle ∧
      (exec.state (t' + 1)).held i = [] ∧
      ∀ r : R,
        i ∉ (exec.state (t' + 1)).mgrQueue r ∧
        (exec.state (t' + 1)).c2m i r = none ∧
        (exec.state (t' + 1)).m2c r i = none ∧
        (exec.state (t' + 1)).mgrAckPending r i = false := by
  have hst := (exec.valid t).2
  rw [hexit] at hst
  have hph1 : (exec.state (t + 1)).phase i = .releasing := by
    rw [hst]; simp [applyAction]
  obtain ⟨t', ht', hact, hidle⟩ :=
    eventually_complete_of_releasing hFair ((exec.state (t + 1)).held i).length (t + 1) hph1 rfl
  have hInv' := exec_inv exec (t' + 1)
  have hpok' := hInv'.phase_ok i
  simp only [PhaseOk, hidle] at hpok'
  refine ⟨t', by omega, hact, hidle, hpok', ?_⟩
  intro r
  have habs := idle_link_absent hInv' hidle r
  exact ⟨habs.2.2.2.2.2.1, habs.2.2.2.1, habs.2.2.2.2.1, habs.2.2.2.2.2.2⟩

end PersistenceAndEventually

/-! ### 9. Concrete Competing Multi-Client / Multi-Resource Execution and Fair Infinite Witness -/

section ConcreteExamples

/-- Executable prefix runner for finite action traces. -/
def runPrefix {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : State n R) : List (Action n R) → Nat → State n R
  | _, 0 => s
  | [], _ + 1 => s
  | a :: rest, t + 1 => runPrefix ord (applyAction ord s a) rest t

/-- Decidable legality checker for a finite action trace starting at `s`. -/
def validTraceFrom {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : State n R → List (Action n R) → Bool
  | _, [] => true
  | s, a :: rest => enabledBool ord a s && validTraceFrom ord (applyAction ord s a) rest

private theorem runPrefix_ge_length {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    ∀ (acts : List (Action n R)) (s : State n R) (t : Nat),
      acts.length ≤ t → runPrefix ord s acts t = runPrefix ord s acts acts.length
  | [], _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | _ :: _, _, 0, h => by simp at h
  | a :: rest, s, t + 1, h => by
    simpa [runPrefix] using
      runPrefix_ge_length ord rest (applyAction ord s a) t (Nat.le_of_succ_le_succ h)

private theorem runPrefix_step_of_lt {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    ∀ (acts : List (Action n R)) (s : State n R),
      validTraceFrom ord s acts = true →
      ∀ (t : Nat) (ht : t < acts.length),
        Step ord (runPrefix ord s acts t) (acts[t]'ht) (runPrefix ord s acts (t + 1))
  | [], _, _, _, ht => by simp at ht
  | a :: rest, s, hv, 0, _ => by
    simp only [validTraceFrom, Bool.and_eq_true] at hv
    have hEn : Enabled ord a s := (enabledBool_eq_true_iff ord a s).mp hv.1
    refine ⟨hEn, ?_⟩
    cases rest <;> rfl
  | a :: rest, s, hv, t + 1, ht => by
    simp only [validTraceFrom, Bool.and_eq_true] at hv
    exact runPrefix_step_of_lt ord rest (applyAction ord s a) hv.2 t (Nat.lt_of_succ_lt_succ ht)

/-- Two clients (`0`, `1`) and three resources (`0`, `1`, `2`):
* Client `0` needs `{0, 1}`.
* Client `1` needs `{1, 2}`.
* Resources `0` and `2` never co-occur in one client's needs, so they share color `0`;
  shared resource `1` receives color `1`. -/
def exNeeds : Needs 2 (Fin 3)
  | 0 => ({0, 1} : Finset (Fin 3))
  | 1 => ({1, 2} : Finset (Fin 3))

def exColor : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 1
  | 2 => 0

theorem exColor_proper : ProperColoring exNeeds exColor := by
  intro i r₁ hr₁ r₂ hr₂ hne
  fin_cases i <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all [exNeeds, exColor]

/-- Concrete computable `NeedOrder` for `exNeeds` and `exColor`:
client `0` acquires `[0, 1]` and client `1` acquires `[2, 1]`. -/
def exOrd : NeedOrder exNeeds exColor where
  list
    | 0 => [0, 1]
    | 1 => [2, 1]
  mem_iff := by
    intro i r
    fin_cases i <;> fin_cases r <;> decide
  strictlyOrdered := by
    intro i
    fin_cases i <;> decide

/-- Concrete 40-step competing multi-client / multi-resource legal execution:
both clients invoke concurrently, acquire their color-0 resources (`0` and `2`) in parallel,
contend on resource `1` (`mgrQueue 1 = [0, 1]` at state 14), client `0` enters `.critical`
(state 17) while client `1` waits in FIFO order, client `0` exits and releases `1`,
manager `1` grants `1` to client `1` even before client `0` finishes releasing `0`,
client `1` enters `.critical` (state 25), and both complete full ack-serialized cleanup
back to `initState` at state 40. -/
def competingTrace : List (Action 2 (Fin 3)) :=
  [ .invoke 0, .invoke 1
  , .sendReq 0 0, .sendReq 1 2
  , .recvReq 0 0, .recvReq 2 1
  , .sendGrant 0 0, .sendGrant 2 1
  , .recvGrant 0 0, .recvGrant 1 2
  , .sendReq 0 1, .sendReq 1 1
  , .recvReq 1 0, .recvReq 1 1
  , .sendGrant 1 0, .recvGrant 0 1
  , .enter 0
  , .exit 0
  , .sendRel 0 1, .recvRel 1 0
  , .sendGrant 1 1
  , .sendAck 1 0, .recvAck 0 1
  , .recvGrant 1 1
  , .enter 1
  , .sendRel 0 0, .recvRel 0 0, .sendAck 0 0, .recvAck 0 0, .complete 0
  , .exit 1
  , .sendRel 1 1, .recvRel 1 1, .sendAck 1 1, .recvAck 1 1
  , .sendRel 1 2, .recvRel 2 1, .sendAck 2 1, .recvAck 1 2, .complete 1 ]

theorem competingTrace_valid :
    validTraceFrom exOrd (initState 2 (Fin 3)) competingTrace = true := by
  decide

/-- Infinite execution extending `competingTrace` with an idle suffix after full cleanup. -/
def competingExec : Execution exOrd where
  state t := runPrefix exOrd (initState 2 (Fin 3)) competingTrace t
  act t := if h : t < competingTrace.length then competingTrace[t]'h else .idle
  init := rfl
  valid t := by
    by_cases h : t < competingTrace.length
    · simp only [h, ↓reduceDIte]
      exact runPrefix_step_of_lt exOrd competingTrace (initState 2 (Fin 3))
        competingTrace_valid t h
    · simp only [h, ↓reduceDIte]
      have hge : competingTrace.length ≤ t := Nat.le_of_not_lt h
      refine ⟨trivial, ?_⟩
      simp only [applyAction]
      rw [runPrefix_ge_length exOrd competingTrace (initState 2 (Fin 3)) (t + 1) (by omega),
          runPrefix_ge_length exOrd competingTrace (initState 2 (Fin 3)) t hge]

/-- Key observable milestones in `competingExec`. -/
theorem competingExec_milestones :
    (competingExec.state 14).mgrQueue 1 = [0, 1] ∧
    competingExec.act 16 = .enter 0 ∧
    (competingExec.state 17).phase 0 = .critical ∧
    competingExec.act 24 = .enter 1 ∧
    (competingExec.state 25).phase 1 = .critical ∧
    competingExec.act 29 = .complete 0 ∧
    competingExec.act 39 = .complete 1 ∧
    competingExec.state 40 = initState 2 (Fin 3) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply state_eq_of_fields
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro r; fin_cases r <;> decide
  · intro r; fin_cases r <;> decide
  · intro r i; fin_cases r <;> fin_cases i <;> decide
  · intro i r; fin_cases i <;> fin_cases r <;> decide
  · intro r i; fin_cases r <;> fin_cases i <;> decide

private theorem competingExec_state_ge_40 {t : Nat} (ht : competingTrace.length ≤ t) :
    competingExec.state t = initState 2 (Fin 3) := by
  change runPrefix exOrd (initState 2 (Fin 3)) competingTrace t = initState 2 (Fin 3)
  rw [runPrefix_ge_length exOrd competingTrace (initState 2 (Fin 3)) t ht]
  exact competingExec_milestones.2.2.2.2.2.2.2

private theorem weaklyFair_of_eventually_disabled {n k : Nat} {R : Type} [DecidableEq R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    (exec : Execution ord) (a : Action n R) (T : Nat)
    (hdis : ∀ t ≥ T, ¬ Enabled ord a (exec.state t)) :
    WeaklyFair exec a := by
  intro t₀ hEn
  exact absurd (hEn (max t₀ T) (Nat.le_max_left _ _)) (hdis (max t₀ T) (Nat.le_max_right _ _))

/-- Concrete witness that `FairExecution` is satisfiable with real competing entries and
real cleanup (all fair protocol actions become permanently disabled once back in `initState`). -/
theorem competingExec_fair : FairExecution competingExec where
  wf_sendReq i r := weaklyFair_of_eventually_disabled competingExec (.sendReq i r)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn
      rcases hEn with ⟨_, hm, _⟩; simp [initState] at hm)
  wf_recvReq r i := weaklyFair_of_eventually_disabled competingExec (.recvReq r i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_sendGrant r i := weaklyFair_of_eventually_disabled competingExec (.sendGrant r i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_recvGrant i r := weaklyFair_of_eventually_disabled competingExec (.recvGrant i r)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn
      rcases hEn with ⟨_, hm, _, _⟩; simp [initState] at hm)
  wf_enter i := weaklyFair_of_eventually_disabled competingExec (.enter i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_exit i := weaklyFair_of_eventually_disabled competingExec (.exit i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_sendRel i r := weaklyFair_of_eventually_disabled competingExec (.sendRel i r)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_recvRel r i := weaklyFair_of_eventually_disabled competingExec (.recvRel r i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_sendAck r i := weaklyFair_of_eventually_disabled competingExec (.sendAck r i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_recvAck i r := weaklyFair_of_eventually_disabled competingExec (.recvAck i r)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)
  wf_complete i := weaklyFair_of_eventually_disabled competingExec (.complete i)
    competingTrace.length (fun t ht hEn => by
      simp only [Enabled, competingExec_state_ge_40 ht] at hEn; simp [initState] at hEn)

/-! ### 10. Negative Logic Examples (Rejected Illegal Behaviors) -/

/-- **Negative Example 1 (Premature Enter)**:
After invoking (state 1, `phase 0 = .acquiring 0`) before acquiring `[0, 1]`, client `0`
cannot take `enter 0`. -/
theorem neg_premature_enter :
    ¬ Enabled exOrd (.enter 0) (competingExec.state 1) ∧
    ∀ s', ¬ Step exOrd (competingExec.state 1) (.enter 0) s' := by
  have hdis : ¬ Enabled exOrd (.enter 0) (competingExec.state 1) := by
    rw [← enabledBool_eq_true_iff]
    decide
  exact ⟨hdis, fun _ hStep => hdis hStep.1⟩

/-- **Negative Example 2 (Queue Jumping)**:
At state 14, `mgrQueue 1 = [0, 1]` and `mgrGranted 1 = false`; manager `1` cannot bypass
client `0` to grant resource `1` to client `1`. -/
theorem neg_queue_jumping :
    ¬ Enabled exOrd (.sendGrant 1 1) (competingExec.state 14) ∧
    ∀ s', ¬ Step exOrd (competingExec.state 14) (.sendGrant 1 1) s' := by
  have hdis : ¬ Enabled exOrd (.sendGrant 1 1) (competingExec.state 14) := by
    rw [← enabledBool_eq_true_iff]
    decide
  exact ⟨hdis, fun _ hStep => hdis hStep.1⟩

/-- **Negative Example 3a (Client-Side Non-Owner Release)**:
At state 17, client `0` holds resource `1` in `.critical` while client `1` does not hold
resource `1`; client `1` cannot send a release for resource `1`. -/
theorem neg_release_by_nonowner_client :
    ¬ Enabled exOrd (.sendRel 1 1) (competingExec.state 17) ∧
    ∀ s', ¬ Step exOrd (competingExec.state 17) (.sendRel 1 1) s' := by
  have hdis : ¬ Enabled exOrd (.sendRel 1 1) (competingExec.state 17) := by
    rw [← enabledBool_eq_true_iff]
    decide
  exact ⟨hdis, fun _ hStep => hdis hStep.1⟩

/-- **Negative Example 3b (Manager-Side Non-Owner Release Rejection)**:
Even if a forged release message from non-owner client `1` were placed on `c2m 1 1` while
client `0` is head of `mgrQueue 1`, manager `1` rejects `recvRel 1 1`. -/
theorem neg_release_by_nonowner_manager :
    let forged := { competingExec.state 17 with c2m := update2 (competingExec.state 17).c2m 1 1 (some .rel) }
    ¬ Enabled exOrd (.recvRel 1 1) forged ∧
    ∀ s', ¬ Step exOrd forged (.recvRel 1 1) s' := by
  intro forged
  have hdis : ¬ Enabled exOrd (.recvRel 1 1) forged := by
    rw [← enabledBool_eq_true_iff]
    decide
  exact ⟨hdis, fun _ hStep => hdis hStep.1⟩

/-- **Negative Example 4 (False Same-Color Ordering)**:
Assigning the same color `0` to both resources `0` and `1` needed by client `0` is not a
proper coloring and admits no `NeedOrder`. -/
def badColor : Fin 3 → Fin 2 := fun _ => 0

theorem neg_false_same_color_not_proper : ¬ ProperColoring exNeeds badColor := by
  intro h
  exact h 0 0 (by decide) 1 (by decide) (by decide) rfl

theorem neg_false_same_color_no_order : IsEmpty (NeedOrder exNeeds badColor) :=
  ⟨fun ord => neg_false_same_color_not_proper ord.properColoring⟩

end ConcreteExamples

end DistributedAlgorithms.IOA.AsyncNetworkColoring
