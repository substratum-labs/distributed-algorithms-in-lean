import DistributedAlgorithms.IOA.BoundedHeader
import Mathlib.Data.Nat.Pairing

/-!
# Concrete lossless finitely-duplicating fair continuations for `BoundedHeader`

This module discharges the abstract continuation premise of
`BoundedHeader.duplicating_reordering_impossible_on_fair_runs` for concrete
weakly fair schedules with countably many local endpoint tasks and explicit
send-occurrence causality on both channels.

Each abstract reachable prefix (including hostile duplicate replay) is realized
from the initial state by tagging receives with earlier send occurrences and
retaining all prefix occurrences in the pending wire queues. The suffix switches
to consuming the oldest pending occurrences under diagonal `Nat.pair` fairness
over the two wire-service slots and all countable endpoint tasks, yielding
losslessness (every send received at least once) and finite duplication (only
finitely many receives per send) on every full execution.
-/

namespace DistributedAlgorithms.IOA.BoundedHeader

section Concrete

variable {S R M F B : Type}

/-- Concrete actions with explicit send-occurrence tags on channel receives and
countably many local endpoint events. -/
inductive ConcreteAction (M F B : Type)
  | submit (m : M)
  | emit (m : M)
  | sendForward (p : F)
  | receiveForward (occ : DataLink.Occurrence F)
  | sendBack (p : B)
  | receiveBack (occ : DataLink.Occurrence B)
  | senderLocal (event : Nat)
  | receiverLocal (event : Nat)
  | idle

/-- Forget send timestamps and local event indices to obtain an abstract
`BoundedHeader.Action`. -/
def ConcreteAction.toAbstract : ConcreteAction M F B → Action M F B
  | .submit m => .submit m
  | .emit m => .emit m
  | .sendForward p => .sendForward p
  | .receiveForward occ => .receiveForward occ.body
  | .sendBack p => .sendBack p
  | .receiveBack occ => .receiveBack occ.body
  | .senderLocal _ => .senderLocal
  | .receiverLocal _ => .receiverLocal
  | .idle => .idle

/-- Nondeterministic independent endpoints with input-enabled submissions and
channel receives, countably many local actions, and a countable grouping of
locally controlled endpoint actions into weakly fair tasks. -/
structure ConcreteProtocol (S R M F B : Type) where
  senderStart : S
  receiverStart : R
  submit : S → M → S → Prop
  submitEnabled : ∀ s m, ∃ s', submit s m s'
  emit : R → M → R → Prop
  sendForward : S → F → S → Prop
  receiveForward : R → F → R → Prop
  forwardEnabled : ∀ r p, ∃ r', receiveForward r p r'
  sendBack : R → B → R → Prop
  receiveBack : S → B → S → Prop
  backEnabled : ∀ s p, ∃ s', receiveBack s p s'
  senderLocal : S → Nat → S → Prop
  receiverLocal : R → Nat → R → Prop
  endpointTask : ConcreteAction M F B → Nat

/-- Project a concrete protocol to an abstract `BoundedHeader.Protocol`. -/
def ConcreteProtocol.toProtocol (P : ConcreteProtocol S R M F B) :
    Protocol S R M F B where
  senderStart := P.senderStart
  receiverStart := P.receiverStart
  submit := P.submit
  emit := P.emit
  sendForward := P.sendForward
  receiveForward := P.receiveForward
  sendBack := P.sendBack
  receiveBack := P.receiveBack
  senderLocal s s' := ∃ k, P.senderLocal s k s'
  receiverLocal r r' := ∃ k, P.receiverLocal r k r'

/-- Tasks `0` and `1` serve the forward and reverse physical channels. Locally
controlled endpoint actions are partitioned into countably many tasks via
`endpointTask`. Inputs (`submit`) and `idle` are not scheduled tasks. -/
def ConcreteProtocol.task (P : ConcreteProtocol S R M F B) :
    ConcreteAction M F B → Option Nat
  | .submit _ | .idle => none
  | .receiveForward _ => some 0
  | .receiveBack _ => some 1
  | a => some (P.endpointTask a + 2)

/-- Concrete configuration carrying endpoint states, pending physical send
occurrences on both wires, the step clock used to stamp sends, and service
counters. -/
structure ConcreteConfig (S R F B : Type) where
  sender : S
  receiver : R
  forward : List (DataLink.Occurrence F)
  back : List (DataLink.Occurrence B)
  clock : Nat
  submitted : Nat
  delivered : Nat

def ConcreteProtocol.initial (P : ConcreteProtocol S R M F B) :
    ConcreteConfig S R F B :=
  ⟨P.senderStart, P.receiverStart, [], [], 0, 0, 0⟩

/-- Concrete operational step: every physical send appends a fresh occurrence
stamped with `c.clock`; every physical receive uses `DataLink.Take` on the
in-flight occurrence list, permitting arbitrary reordering, retention, or
consumption while preventing fabrication. -/
inductive ConcreteStep (P : ConcreteProtocol S R M F B) :
    ConcreteConfig S R F B → ConcreteAction M F B → ConcreteConfig S R F B → Prop
  | submit (c : ConcreteConfig S R F B) (m : M) (s : S) :
      P.submit c.sender m s →
      ConcreteStep P c (.submit m)
        { c with sender := s, clock := c.clock + 1, submitted := c.submitted + 1 }
  | emit (c : ConcreteConfig S R F B) (m : M) (r : R) :
      P.emit c.receiver m r →
      ConcreteStep P c (.emit m)
        { c with receiver := r, clock := c.clock + 1, delivered := c.delivered + 1 }
  | sendForward (c : ConcreteConfig S R F B) (p : F) (s : S) :
      P.sendForward c.sender p s →
      ConcreteStep P c (.sendForward p)
        { c with
          sender := s
          forward := c.forward ++ [⟨c.clock, p⟩]
          clock := c.clock + 1 }
  | receiveForward (c : ConcreteConfig S R F B) (occ : DataLink.Occurrence F)
      (forward' : List (DataLink.Occurrence F)) (r : R) :
      DataLink.Take occ c.forward forward' →
      P.receiveForward c.receiver occ.body r →
      ConcreteStep P c (.receiveForward occ)
        { c with receiver := r, forward := forward', clock := c.clock + 1 }
  | sendBack (c : ConcreteConfig S R F B) (p : B) (r : R) :
      P.sendBack c.receiver p r →
      ConcreteStep P c (.sendBack p)
        { c with
          receiver := r
          back := c.back ++ [⟨c.clock, p⟩]
          clock := c.clock + 1 }
  | receiveBack (c : ConcreteConfig S R F B) (occ : DataLink.Occurrence B)
      (back' : List (DataLink.Occurrence B)) (s : S) :
      DataLink.Take occ c.back back' →
      P.receiveBack c.sender occ.body s →
      ConcreteStep P c (.receiveBack occ)
        { c with sender := s, back := back', clock := c.clock + 1 }
  | senderLocal (c : ConcreteConfig S R F B) (event : Nat) (s : S) :
      P.senderLocal c.sender event s →
      ConcreteStep P c (.senderLocal event)
        { c with sender := s, clock := c.clock + 1 }
  | receiverLocal (c : ConcreteConfig S R F B) (event : Nat) (r : R) :
      P.receiverLocal c.receiver event r →
      ConcreteStep P c (.receiverLocal event)
        { c with receiver := r, clock := c.clock + 1 }
  | idle (c : ConcreteConfig S R F B) :
      ConcreteStep P c .idle { c with clock := c.clock + 1 }

def ConcreteEnabled (P : ConcreteProtocol S R M F B) (t : Nat)
    (c : ConcreteConfig S R F B) : Prop :=
  ∃ a d, P.task a = some t ∧ ConcreteStep P c a d

/-- A full infinite concrete execution starting at `P.initial`. -/
structure ConcreteRun (P : ConcreteProtocol S R M F B) where
  state : Nat → ConcreteConfig S R F B
  start : state 0 = P.initial
  action : Nat → ConcreteAction M F B
  step : ∀ t, ConcreteStep P (state t) (action t) (state (t + 1))

/-- Concrete weak fairness for all countable endpoint tasks and both physical
wire slots, together with explicit send-occurrence causality, losslessness
(every send received at least once), and finite duplication (only finitely many
receives per send) on both channels. -/
structure ConcreteRun.Fair {P : ConcreteProtocol S R M F B} (e : ConcreteRun P) : Prop where
  taskFair : ∀ t k, (∀ n ≥ k, ConcreteEnabled P t (e.state n)) →
    ∃ n ≥ k, P.task (e.action n) = some t
  forwardCausal : ∀ t occ, e.action t = .receiveForward occ →
    occ.sentAt < t ∧ e.action occ.sentAt = .sendForward occ.body
  backCausal : ∀ t occ, e.action t = .receiveBack occ →
    occ.sentAt < t ∧ e.action occ.sentAt = .sendBack occ.body
  forwardLossless : ∀ t p, e.action t = .sendForward p →
    ∃ u, t < u ∧ e.action u = .receiveForward ⟨t, p⟩
  backLossless : ∀ t p, e.action t = .sendBack p →
    ∃ u, t < u ∧ e.action u = .receiveBack ⟨t, p⟩
  forwardFinitelyDuplicated : ∀ occ, ∃ bound, ∀ u,
    e.action u = .receiveForward occ → u ≤ bound
  backFinitelyDuplicated : ∀ occ, ∃ bound, ∀ u,
    e.action u = .receiveBack occ → u ≤ bound

theorem ConcreteStep.clock_succ {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    (h : ConcreteStep P c a d) : d.clock = c.clock + 1 := by
  cases h <;> rfl

theorem ConcreteRun.clock_eq {P : ConcreteProtocol S R M F B}
    (e : ConcreteRun P) (t : Nat) : (e.state t).clock = t := by
  induction t with
  | zero => rw [e.start]; rfl
  | succ t ih => rw [(e.step t).clock_succ, ih]

private theorem take_pairwise {A : Type} {R : A → A → Prop}
    {x : A} {l l' : List A} (h : DataLink.Take x l l') (hp : l.Pairwise R) :
    l'.Pairwise R := by
  cases h with
  | retain _ _ => exact hp
  | remove before after =>
    rw [List.pairwise_append] at hp ⊢
    obtain ⟨hb, hca, hcross⟩ := hp
    refine ⟨hb, (List.pairwise_cons.mp hca).2, fun a ha b hb' => ?_⟩
    exact hcross a ha b (by simp [hb'])

private theorem pairwise_append_singleton {A : Type} {R : A → A → Prop}
    {l : List A} {x : A} (hp : l.Pairwise R) (h : ∀ a ∈ l, R a x) :
    (l ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  refine ⟨hp, List.Pairwise.cons (by simp) .nil, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact h a ha

private theorem ConcreteStep.forward_wire_step {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    {action : Nat → ConcreteAction M F B} {t : Nat}
    (hstep : ConcreteStep P c a d) (hclock : c.clock = t) (hact : action t = a)
    (hcausal : ∀ occ ∈ c.forward, occ.sentAt < t ∧ action occ.sentAt = .sendForward occ.body)
    (hpair : c.forward.Pairwise (fun x y => x.sentAt < y.sentAt)) :
    (∀ occ ∈ d.forward, occ.sentAt < t + 1 ∧ action occ.sentAt = .sendForward occ.body) ∧
    d.forward.Pairwise (fun x y => x.sentAt < y.sentAt) := by
  cases hstep with
  | sendForward p s _ =>
    dsimp only
    rw [hclock]
    refine ⟨fun occ hocc => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hocc
      rcases hocc with hold | rfl
      · obtain ⟨hlt, hsent⟩ := hcausal occ hold
        exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩
      · exact ⟨Nat.lt_succ_self t, hact⟩
    · exact pairwise_append_singleton hpair fun x hx => (hcausal x hx).1
  | receiveForward occ forward' r take _ =>
    dsimp only
    refine ⟨fun x hx => ?_, take_pairwise take hpair⟩
    obtain ⟨hlt, hsent⟩ := hcausal x (take.subset hx)
    exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩
  | submit | emit | sendBack | receiveBack | senderLocal | receiverLocal | idle =>
    dsimp only
    refine ⟨fun x hx => ?_, hpair⟩
    obtain ⟨hlt, hsent⟩ := hcausal x hx
    exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩

private theorem ConcreteStep.back_wire_step {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    {action : Nat → ConcreteAction M F B} {t : Nat}
    (hstep : ConcreteStep P c a d) (hclock : c.clock = t) (hact : action t = a)
    (hcausal : ∀ occ ∈ c.back, occ.sentAt < t ∧ action occ.sentAt = .sendBack occ.body)
    (hpair : c.back.Pairwise (fun x y => x.sentAt < y.sentAt)) :
    (∀ occ ∈ d.back, occ.sentAt < t + 1 ∧ action occ.sentAt = .sendBack occ.body) ∧
    d.back.Pairwise (fun x y => x.sentAt < y.sentAt) := by
  cases hstep with
  | sendBack p r _ =>
    dsimp only
    rw [hclock]
    refine ⟨fun occ hocc => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hocc
      rcases hocc with hold | rfl
      · obtain ⟨hlt, hsent⟩ := hcausal occ hold
        exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩
      · exact ⟨Nat.lt_succ_self t, hact⟩
    · exact pairwise_append_singleton hpair fun x hx => (hcausal x hx).1
  | receiveBack occ back' s take _ =>
    dsimp only
    refine ⟨fun x hx => ?_, take_pairwise take hpair⟩
    obtain ⟨hlt, hsent⟩ := hcausal x (take.subset hx)
    exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩
  | submit | emit | sendForward | receiveForward | senderLocal | receiverLocal | idle =>
    dsimp only
    refine ⟨fun x hx => ?_, hpair⟩
    obtain ⟨hlt, hsent⟩ := hcausal x hx
    exact ⟨Nat.lt_succ_of_lt hlt, hsent⟩

theorem ConcreteRun.forward_wire_inv {P : ConcreteProtocol S R M F B}
    (e : ConcreteRun P) (t : Nat) :
    (∀ occ ∈ (e.state t).forward,
      occ.sentAt < t ∧ e.action occ.sentAt = .sendForward occ.body) ∧
    (e.state t).forward.Pairwise (fun x y => x.sentAt < y.sentAt) := by
  induction t with
  | zero =>
    rw [e.start]
    simp [ConcreteProtocol.initial]
  | succ t ih =>
    exact (e.step t).forward_wire_step (e.clock_eq t) rfl ih.1 ih.2

theorem ConcreteRun.back_wire_inv {P : ConcreteProtocol S R M F B}
    (e : ConcreteRun P) (t : Nat) :
    (∀ occ ∈ (e.state t).back,
      occ.sentAt < t ∧ e.action occ.sentAt = .sendBack occ.body) ∧
    (e.state t).back.Pairwise (fun x y => x.sentAt < y.sentAt) := by
  induction t with
  | zero =>
    rw [e.start]
    simp [ConcreteProtocol.initial]
  | succ t ih =>
    exact (e.step t).back_wire_step (e.clock_eq t) rfl ih.1 ih.2

private theorem ConcreteStep.receiveForward_mem {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    {occ : DataLink.Occurrence F}
    (hstep : ConcreteStep P c a d) (ha : a = .receiveForward occ) :
    occ ∈ c.forward := by
  cases hstep with
  | receiveForward occ' forward' r take _ =>
    cases ha
    exact take.mem
  | submit | emit | sendForward | sendBack | receiveBack
  | senderLocal | receiverLocal | idle =>
    cases ha

private theorem ConcreteStep.receiveBack_mem {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    {occ : DataLink.Occurrence B}
    (hstep : ConcreteStep P c a d) (ha : a = .receiveBack occ) :
    occ ∈ c.back := by
  cases hstep with
  | receiveBack occ' back' s take _ =>
    cases ha
    exact take.mem
  | submit | emit | sendForward | receiveForward | sendBack
  | senderLocal | receiverLocal | idle =>
    cases ha

private theorem ConcreteStep.sendForward_mem {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B} {p : F}
    (hstep : ConcreteStep P c a d) (ha : a = .sendForward p) :
    ⟨c.clock, p⟩ ∈ d.forward := by
  cases hstep with
  | sendForward p' s _ =>
    cases ha
    simp
  | submit | emit | receiveForward | sendBack | receiveBack
  | senderLocal | receiverLocal | idle =>
    cases ha

private theorem ConcreteStep.sendBack_mem {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B} {p : B}
    (hstep : ConcreteStep P c a d) (ha : a = .sendBack p) :
    ⟨c.clock, p⟩ ∈ d.back := by
  cases hstep with
  | sendBack p' r _ =>
    cases ha
    simp
  | submit | emit | sendForward | receiveForward | receiveBack
  | senderLocal | receiverLocal | idle =>
    cases ha

theorem ConcreteRun.forward_causal {P : ConcreteProtocol S R M F B}
    (e : ConcreteRun P) {t : Nat} {occ : DataLink.Occurrence F}
    (h : e.action t = .receiveForward occ) :
    occ.sentAt < t ∧ e.action occ.sentAt = .sendForward occ.body :=
  (e.forward_wire_inv t).1 occ ((e.step t).receiveForward_mem h)

theorem ConcreteRun.back_causal {P : ConcreteProtocol S R M F B}
    (e : ConcreteRun P) {t : Nat} {occ : DataLink.Occurrence B}
    (h : e.action t = .receiveBack occ) :
    occ.sentAt < t ∧ e.action occ.sentAt = .sendBack occ.body :=
  (e.back_wire_inv t).1 occ ((e.step t).receiveBack_mem h)

/-! ### Finite concrete prefixes -/

/-- A finite legal execution prefix of length `len` starting from `P.initial`. -/
structure ConcretePrefix (P : ConcreteProtocol S R M F B) where
  len : Nat
  state : Nat → ConcreteConfig S R F B
  action : Nat → ConcreteAction M F B
  start : state 0 = P.initial
  step : ∀ t < len, ConcreteStep P (state t) (action t) (state (t + 1))

/-- A prefix is retaining if no prefix step removes an occurrence from either
wire, so every prefix send remains pending when the consuming suffix begins. -/
def ConcretePrefix.Retaining {P : ConcreteProtocol S R M F B}
    (pref : ConcretePrefix P) : Prop :=
  ∀ t < pref.len,
    (∀ occ ∈ (pref.state t).forward, occ ∈ (pref.state (t + 1)).forward) ∧
    (∀ occ ∈ (pref.state t).back, occ ∈ (pref.state (t + 1)).back)

def ConcretePrefix.snoc {P : ConcreteProtocol S R M F B}
    (pref : ConcretePrefix P) (a : ConcreteAction M F B) (d : ConcreteConfig S R F B)
    (hstep : ConcreteStep P (pref.state pref.len) a d) : ConcretePrefix P where
  len := pref.len + 1
  state t := if t ≤ pref.len then pref.state t else d
  action t := if t < pref.len then pref.action t else a
  start := by
    rw [ite_eq_left (Nat.zero_le _)]
    exact pref.start
  step t ht := by
    by_cases hlt : t < pref.len
    · have hle : t ≤ pref.len := Nat.le_of_lt hlt
      have hle' : t + 1 ≤ pref.len := hlt
      rw [ite_eq_left hle, ite_eq_left hlt, ite_eq_left hle']
      exact pref.step t hlt
    · have heq : t = pref.len := by omega
      subst heq
      rw [ite_eq_left (Nat.le_refl _), ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.not_succ_le_self _)]
      exact hstep

private theorem ConcretePrefix.snoc_last {P : ConcreteProtocol S R M F B}
    (pref : ConcretePrefix P) (a : ConcreteAction M F B) (d : ConcreteConfig S R F B)
    (hstep : ConcreteStep P (pref.state pref.len) a d) :
    (pref.snoc a d hstep).state (pref.snoc a d hstep).len = d :=
  ite_eq_right (Nat.not_succ_le_self _)

private theorem ConcretePrefix.snoc_retaining {P : ConcreteProtocol S R M F B}
    {pref : ConcretePrefix P} (hret : pref.Retaining)
    (a : ConcreteAction M F B) (d : ConcreteConfig S R F B)
    (hstep : ConcreteStep P (pref.state pref.len) a d)
    (hfw : ∀ occ ∈ (pref.state pref.len).forward, occ ∈ d.forward)
    (hbk : ∀ occ ∈ (pref.state pref.len).back, occ ∈ d.back) :
    (pref.snoc a d hstep).Retaining := by
  intro t ht
  by_cases hlt : t < pref.len
  · have hle : t ≤ pref.len := Nat.le_of_lt hlt
    have hle' : t + 1 ≤ pref.len := hlt
    have h1 : (pref.snoc a d hstep).state t = pref.state t := ite_eq_left hle
    have h2 : (pref.snoc a d hstep).state (t + 1) = pref.state (t + 1) := ite_eq_left hle'
    rw [h1, h2]
    exact hret t hlt
  · change t < pref.len + 1 at ht
    have heq : t = pref.len := by omega
    subst heq
    have h1 : (pref.snoc a d hstep).state pref.len = pref.state pref.len :=
      ite_eq_left (Nat.le_refl _)
    have h2 : (pref.snoc a d hstep).state (pref.len + 1) = d :=
      ite_eq_right (Nat.not_succ_le_self _)
    rw [h1, h2]
    exact ⟨hfw, hbk⟩

private theorem ConcretePrefix.retaining_le {P : ConcreteProtocol S R M F B}
    {pref : ConcretePrefix P} (hret : pref.Retaining) :
    ∀ t ≤ pref.len,
      (∀ occ ∈ (pref.state t).forward, occ ∈ (pref.state pref.len).forward) ∧
      (∀ occ ∈ (pref.state t).back, occ ∈ (pref.state pref.len).back) := by
  intro t ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  induction k generalizing t with
  | zero =>
    have heq : t = pref.len := by omega
    subst heq
    exact ⟨fun _ h => h, fun _ h => h⟩
  | succ k ih =>
    have hlt : t < pref.len := by omega
    have ht1 : t + 1 ≤ pref.len := hlt
    have hk' : pref.len = (t + 1) + k := by omega
    obtain ⟨hfw1, hbk1⟩ := hret t hlt
    obtain ⟨hfw2, hbk2⟩ := ih (t + 1) ht1 hk'
    exact ⟨fun occ h => hfw2 occ (hfw1 occ h), fun occ h => hbk2 occ (hbk1 occ h)⟩

/-! ### Polymorphic consuming-FIFO queue lemmas -/

private theorem wire_prefix_while_no_recv {A : Type} {L : Nat}
    {wire : Nat → List (DataLink.Occurrence A)}
    {recv : Nat → DataLink.Occurrence A → Prop}
    (hstep : ∀ t ≥ L,
      (wire (t + 1) = wire t ∧ ∀ x, ¬ recv t x) ∨
      (∃ p, wire (t + 1) = wire t ++ [⟨t, p⟩] ∧ ∀ x, ¬ recv t x) ∨
      (∃ x tail, wire t = x :: tail ∧ recv t x ∧ wire (t + 1) = tail))
    {s : Nat} {pre suf : List (DataLink.Occurrence A)} {occ : DataLink.Occurrence A}
    (hsL : L ≤ s) (hstart : wire s = pre ++ occ :: suf) :
    ∀ k, (∀ w, s ≤ w → w < s + k → ∀ x, ¬ recv w x) →
      ∃ suf', wire (s + k) = pre ++ occ :: suf' := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨suf, by simpa only [Nat.add_zero] using hstart⟩
  | succ k ih =>
    intro hno
    obtain ⟨suf', hsuf'⟩ := ih (fun w hsw hwk => hno w hsw (Nat.lt_succ_of_lt hwk))
    have hge : L ≤ s + k := Nat.le_trans hsL (Nat.le_add_right s k)
    rcases hstep (s + k) hge with ⟨heq, _⟩ | ⟨p, heq, _⟩ | ⟨x, tail, _, hrec, _⟩
    · exact ⟨suf', by rw [← Nat.add_assoc, heq, hsuf']⟩
    · refine ⟨suf' ++ [⟨s + k, p⟩], ?_⟩
      rw [← Nat.add_assoc, heq, hsuf', List.append_assoc, List.cons_append]
    · exact absurd hrec (hno (s + k) (Nat.le_add_right s k) (Nat.lt_succ_self (s + k)) x)

private theorem exists_recv_from {A : Type} {L : Nat}
    {wire : Nat → List (DataLink.Occurrence A)}
    {recv : Nat → DataLink.Occurrence A → Prop}
    (hstep : ∀ t ≥ L,
      (wire (t + 1) = wire t ∧ ∀ x, ¬ recv t x) ∨
      (∃ p, wire (t + 1) = wire t ++ [⟨t, p⟩] ∧ ∀ x, ¬ recv t x) ∨
      (∃ x tail, wire t = x :: tail ∧ recv t x ∧ wire (t + 1) = tail))
    (hfair : ∀ s ≥ L, (∀ t ≥ s, wire t ≠ []) → ∃ t ≥ s, ∃ x, recv t x)
    {s : Nat} {pre suf : List (DataLink.Occurrence A)} {occ : DataLink.Occurrence A}
    (hsL : L ≤ s) (hstart : wire s = pre ++ occ :: suf) :
    ∃ k, ∃ x, recv (s + k) x := by
  have hex : ∃ u ≥ s, ∃ x, recv u x := by
    by_contra hnone
    have hnonempty : ∀ t ≥ s, wire t ≠ [] := by
      intro t hst
      obtain ⟨suf', hsuf'⟩ :=
        wire_prefix_while_no_recv hstep hsL hstart (t - s) fun w hsw _ x hx =>
          hnone ⟨w, hsw, x, hx⟩
      rw [Nat.add_sub_of_le hst] at hsuf'
      rw [hsuf']
      cases pre <;> simp
    exact hnone (hfair s hsL hnonempty)
  obtain ⟨u, hu, x, hx⟩ := hex
  exact ⟨u - s, x, by rwa [Nat.add_sub_of_le hu]⟩

/-- FIFO rank argument: once an occurrence is in a consuming fair wire at or
after `L`, its prefix rank strictly drops at each wire receive until it is
consumed. -/
private theorem fifo_eventually_received {A : Type} {L : Nat}
    {wire : Nat → List (DataLink.Occurrence A)}
    {recv : Nat → DataLink.Occurrence A → Prop}
    (hstep : ∀ t ≥ L,
      (wire (t + 1) = wire t ∧ ∀ x, ¬ recv t x) ∨
      (∃ p, wire (t + 1) = wire t ++ [⟨t, p⟩] ∧ ∀ x, ¬ recv t x) ∨
      (∃ x tail, wire t = x :: tail ∧ recv t x ∧ wire (t + 1) = tail))
    (hfair : ∀ s ≥ L, (∀ t ≥ s, wire t ≠ []) → ∃ t ≥ s, ∃ x, recv t x)
    {occ : DataLink.Occurrence A} :
    ∀ n s pre suf, L ≤ s → pre.length = n → wire s = pre ++ occ :: suf →
      ∃ u ≥ s, recv u occ := by
  classical
  intro n
  induction n with
  | zero =>
    intro s pre suf hsL hlen hstart
    have hpre : pre = [] := List.eq_nil_of_length_eq_zero hlen
    subst hpre
    have hex := exists_recv_from hstep hfair hsL hstart
    let k := Nat.find hex
    have hspec : ∃ x, recv (s + k) x := Nat.find_spec hex
    have hmin : ∀ w, s ≤ w → w < s + k → ∀ x, ¬ recv w x := by
      intro w hsw hwk x hx
      have hlt : w - s < k := by omega
      exact Nat.find_min hex hlt ⟨x, by rwa [Nat.add_sub_of_le hsw]⟩
    obtain ⟨suf', hsuf'⟩ := wire_prefix_while_no_recv hstep hsL hstart k hmin
    have hge : L ≤ s + k := Nat.le_trans hsL (Nat.le_add_right s k)
    rcases hstep (s + k) hge with ⟨_, hno⟩ | ⟨_, _, hno⟩ | ⟨x, tail, hcons, hrec, _⟩
    · obtain ⟨y, hy⟩ := hspec; exact absurd hy (hno y)
    · obtain ⟨y, hy⟩ := hspec; exact absurd hy (hno y)
    · rw [List.nil_append] at hsuf'
      rw [hsuf'] at hcons
      cases hcons
      exact ⟨s + k, Nat.le_add_right s k, hrec⟩
  | succ n ih =>
    intro s pre suf hsL hlen hstart
    cases pre with
    | nil => simp at hlen
    | cons a pre' =>
      have hlen' : pre'.length = n := by simpa using hlen
      have hex := exists_recv_from hstep hfair hsL hstart
      let k := Nat.find hex
      have hspec : ∃ x, recv (s + k) x := Nat.find_spec hex
      have hmin : ∀ w, s ≤ w → w < s + k → ∀ x, ¬ recv w x := by
        intro w hsw hwk x hx
        have hlt : w - s < k := by omega
        exact Nat.find_min hex hlt ⟨x, by rwa [Nat.add_sub_of_le hsw]⟩
      obtain ⟨suf', hsuf'⟩ := wire_prefix_while_no_recv hstep hsL hstart k hmin
      have hge : L ≤ s + k := Nat.le_trans hsL (Nat.le_add_right s k)
      rcases hstep (s + k) hge with ⟨_, hno⟩ | ⟨_, _, hno⟩ | ⟨x, tail, hcons, _, hnext⟩
      · obtain ⟨y, hy⟩ := hspec; exact absurd hy (hno y)
      · obtain ⟨y, hy⟩ := hspec; exact absurd hy (hno y)
      · rw [List.cons_append] at hsuf'
        rw [hsuf'] at hcons
        cases hcons
        have hsL' : L ≤ s + k + 1 := by omega
        obtain ⟨u, hu, hrec⟩ := ih (s + k + 1) pre' suf' hsL' hlen' hnext
        exact ⟨u, by omega, hrec⟩

/-- Finite duplication on a consuming suffix: once an occurrence is consumed at
or after `L`, every remaining or subsequently sent occurrence has a strictly
larger timestamp, so it can never be received again. -/
private theorem fifo_finitely_received {A : Type} {L : Nat}
    {wire : Nat → List (DataLink.Occurrence A)}
    {recv : Nat → DataLink.Occurrence A → Prop}
    (hstep : ∀ t ≥ L,
      (wire (t + 1) = wire t ∧ ∀ x, ¬ recv t x) ∨
      (∃ p, wire (t + 1) = wire t ++ [⟨t, p⟩] ∧ ∀ x, ¬ recv t x) ∨
      (∃ x tail, wire t = x :: tail ∧ recv t x ∧ wire (t + 1) = tail))
    (huniq : ∀ t x y, recv t x → recv t y → x = y)
    (hlt : ∀ t, ∀ x ∈ wire t, x.sentAt < t)
    (hpair : ∀ t, (wire t).Pairwise (fun x y => x.sentAt < y.sentAt))
    (occ : DataLink.Occurrence A) :
    ∃ bound, ∀ u, recv u occ → u ≤ bound := by
  by_cases h : ∃ u ≥ L, recv u occ
  · obtain ⟨u, huL, hrec⟩ := h
    rcases hstep u huL with ⟨_, hno⟩ | ⟨_, _, hno⟩ | ⟨x, tail, hcons, hrec', hnext⟩
    · exact absurd hrec (hno occ)
    · exact absurd hrec (hno occ)
    · have hxeq : x = occ := huniq u x occ hrec' hrec
      subst x
      have hocc_lt : occ.sentAt < u := hlt u occ (by rw [hcons]; simp)
      have htail_gt : ∀ y ∈ tail, occ.sentAt < y.sentAt := by
        have hp := hpair u
        rw [hcons, List.pairwise_cons] at hp
        exact hp.1
      have hafter : ∀ k, ∀ y ∈ wire (u + 1 + k), occ.sentAt < y.sentAt := by
        intro k
        induction k with
        | zero =>
          intro y hy
          rw [Nat.add_zero, hnext] at hy
          exact htail_gt y hy
        | succ k ih =>
          intro y hy
          have hge : L ≤ u + 1 + k := by omega
          rcases hstep (u + 1 + k) hge with ⟨heq, _⟩ | ⟨p, heq, _⟩ | ⟨hd, tl, hhd, _, htl⟩
          · rw [← Nat.add_assoc, heq] at hy
            exact ih y hy
          · rw [← Nat.add_assoc, heq] at hy
            simp only [List.mem_append, List.mem_singleton] at hy
            rcases hy with hold | rfl
            · exact ih y hold
            · dsimp only
              omega
          · rw [← Nat.add_assoc, htl] at hy
            exact ih y (by rw [hhd]; simp [hy])
      refine ⟨u, fun v hv => ?_⟩
      by_contra hgt
      have hv1 : u + 1 ≤ v := by omega
      have hvL : L ≤ v := by omega
      rcases hstep v hvL with ⟨_, hno⟩ | ⟨_, _, hno⟩ | ⟨x', tl', hcons', hrec'', _⟩
      · exact absurd hv (hno occ)
      · exact absurd hv (hno occ)
      · have hxeq' : x' = occ := huniq v x' occ hrec'' hv
        subst x'
        have hmem : occ ∈ wire (u + 1 + (v - (u + 1))) := by
          rw [Nat.add_sub_of_le hv1, hcons']
          simp
        exact Nat.lt_irrefl _ (hafter (v - (u + 1)) occ hmem)
  · refine ⟨L, fun u hu => ?_⟩
    by_contra hgt
    exact h ⟨u, by omega, hu⟩

/-! ### Diagonal consuming fair suffix scheduler -/

section Scheduler

open Classical

private theorem ConcreteStep.submitted_eq_of_task {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B} {τ : Nat}
    (hstep : ConcreteStep P c a d) (htask : P.task a = some τ) :
    d.submitted = c.submitted := by
  cases hstep with
  | submit => simp [ConcreteProtocol.task] at htask
  | emit | sendForward | receiveForward | sendBack | receiveBack
  | senderLocal | receiverLocal | idle => rfl

private theorem ConcreteEnabled.forward_nonempty {P : ConcreteProtocol S R M F B}
    {d : ConcreteConfig S R F B} (h : ConcreteEnabled P 0 d) :
    d.forward ≠ [] := by
  obtain ⟨a, d', htask, hstep⟩ := h
  cases hstep with
  | receiveForward occ _ _ take _ =>
    intro hempty
    rw [hempty] at take
    exact List.not_mem_nil take.mem
  | submit | emit | sendForward | sendBack | receiveBack
  | senderLocal | receiverLocal | idle =>
    simp [ConcreteProtocol.task] at htask

private theorem ConcreteEnabled.back_nonempty {P : ConcreteProtocol S R M F B}
    {d : ConcreteConfig S R F B} (h : ConcreteEnabled P 1 d) :
    d.back ≠ [] := by
  obtain ⟨a, d', htask, hstep⟩ := h
  cases hstep with
  | receiveBack occ _ _ take _ =>
    intro hempty
    rw [hempty] at take
    exact List.not_mem_nil take.mem
  | submit | emit | sendForward | receiveForward | sendBack
  | senderLocal | receiverLocal | idle =>
    simp [ConcreteProtocol.task] at htask

private theorem action_of_task_zero {P : ConcreteProtocol S R M F B}
    {a : ConcreteAction M F B} (h : P.task a = some 0) :
    ∃ occ, a = .receiveForward occ := by
  cases a with
  | receiveForward occ => exact ⟨occ, rfl⟩
  | submit | emit | sendForward | sendBack | receiveBack
  | senderLocal | receiverLocal | idle =>
    simp [ConcreteProtocol.task] at h

private theorem action_of_task_one {P : ConcreteProtocol S R M F B}
    {a : ConcreteAction M F B} (h : P.task a = some 1) :
    ∃ occ, a = .receiveBack occ := by
  cases a with
  | receiveBack occ => exact ⟨occ, rfl⟩
  | submit | emit | sendForward | receiveForward | sendBack
  | senderLocal | receiverLocal | idle =>
    simp [ConcreteProtocol.task] at h

private theorem ConcreteStep.forward_cases_of_endpoint {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B} {k : Nat}
    (hstep : ConcreteStep P c a d) (htask : P.task a = some (k + 2)) :
    (d.forward = c.forward ∧ ∀ x, a ≠ .receiveForward x) ∨
    (∃ p, d.forward = c.forward ++ [⟨c.clock, p⟩] ∧ ∀ x, a ≠ .receiveForward x) := by
  cases hstep with
  | sendForward p s _ =>
    exact Or.inr ⟨p, rfl, fun _ h => nomatch h⟩
  | receiveForward =>
    simp [ConcreteProtocol.task] at htask
  | submit | emit | sendBack | receiveBack | senderLocal | receiverLocal | idle =>
    exact Or.inl ⟨rfl, fun _ h => nomatch h⟩

private theorem ConcreteStep.back_cases_of_endpoint {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B} {k : Nat}
    (hstep : ConcreteStep P c a d) (htask : P.task a = some (k + 2)) :
    (d.back = c.back ∧ ∀ x, a ≠ .receiveBack x) ∨
    (∃ p, d.back = c.back ++ [⟨c.clock, p⟩] ∧ ∀ x, a ≠ .receiveBack x) := by
  cases hstep with
  | sendBack p r _ =>
    exact Or.inr ⟨p, rfl, fun _ h => nomatch h⟩
  | receiveBack =>
    simp [ConcreteProtocol.task] at htask
  | submit | emit | sendForward | receiveForward | senderLocal | receiverLocal | idle =>
    exact Or.inl ⟨rfl, fun _ h => nomatch h⟩

/-- One step of the consuming fair suffix scheduler at global step `n`:
slots `0` and `1` consume the oldest pending forward/reverse occurrence (using
input-enabled endpoint receives), and slot `k + 2` serves endpoint task `k + 2`
whenever enabled. No new submissions occur. -/
private noncomputable def fairNext (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) :
    ConcreteAction M F B × ConcreteConfig S R F B :=
  match n.unpair.1 with
  | 0 =>
    match d.forward with
    | [] => (.idle, { d with clock := d.clock + 1 })
    | occ :: tail =>
      let r := Classical.choose (P.forwardEnabled d.receiver occ.body)
      (.receiveForward occ, { d with receiver := r, forward := tail, clock := d.clock + 1 })
  | 1 =>
    match d.back with
    | [] => (.idle, { d with clock := d.clock + 1 })
    | occ :: tail =>
      let s := Classical.choose (P.backEnabled d.sender occ.body)
      (.receiveBack occ, { d with sender := s, back := tail, clock := d.clock + 1 })
  | k + 2 =>
    if h : ConcreteEnabled P (k + 2) d then
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
    else
      (.idle, { d with clock := d.clock + 1 })

private theorem fairNext_step (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) :
    ConcreteStep P d (fairNext P n d).1 (fairNext P n d).2 := by
  unfold fairNext
  cases hslot : n.unpair.1 with
  | zero =>
    dsimp only
    cases hfw : d.forward with
    | nil => simpa only [hfw] using (ConcreteStep.idle (P := P) d)
    | cons occ tail =>
      dsimp only
      have hr := Classical.choose_spec (P.forwardEnabled d.receiver occ.body)
      have htake : DataLink.Take occ d.forward tail := by
        rw [hfw]
        exact .remove [] tail
      exact .receiveForward d occ tail _ htake hr
  | succ m =>
    cases m with
    | zero =>
      dsimp only
      cases hbk : d.back with
      | nil => simpa only [hbk] using (ConcreteStep.idle (P := P) d)
      | cons occ tail =>
        dsimp only
        have hs := Classical.choose_spec (P.backEnabled d.sender occ.body)
        have htake : DataLink.Take occ d.back tail := by
          rw [hbk]
          exact .remove [] tail
        exact .receiveBack d occ tail _ htake hs
    | succ k =>
      dsimp only
      split
      next h => exact (Classical.choose_spec (Classical.choose_spec h)).2
      next => exact .idle d

private theorem fairNext_submitted (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) :
    (fairNext P n d).2.submitted = d.submitted := by
  unfold fairNext
  cases hslot : n.unpair.1 with
  | zero =>
    dsimp only
    cases d.forward <;> rfl
  | succ m =>
    cases m with
    | zero =>
      dsimp only
      cases d.back <;> rfl
    | succ k =>
      dsimp only
      split
      next h =>
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        exact hspec.2.submitted_eq_of_task hspec.1
      next => rfl

private theorem fairNext_serves (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) (τ : Nat)
    (hslot : n.unpair.1 = τ) (hen : ConcreteEnabled P τ d) :
    P.task (fairNext P n d).1 = some τ := by
  unfold fairNext
  rw [hslot]
  cases τ with
  | zero =>
    dsimp only
    cases hfw : d.forward with
    | nil => exact absurd hfw hen.forward_nonempty
    | cons occ tail => rfl
  | succ m =>
    cases m with
    | zero =>
      dsimp only
      cases hbk : d.back with
      | nil => exact absurd hbk hen.back_nonempty
      | cons occ tail => rfl
    | succ k =>
      dsimp only
      rw [dite_eq_left hen]
      exact (Classical.choose_spec (Classical.choose_spec hen)).1

private theorem fairNext_forward_cases (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) :
    ((fairNext P n d).2.forward = d.forward ∧ ∀ x, (fairNext P n d).1 ≠ .receiveForward x) ∨
    (∃ p, (fairNext P n d).2.forward = d.forward ++ [⟨d.clock, p⟩] ∧
      ∀ x, (fairNext P n d).1 ≠ .receiveForward x) ∨
    (∃ x tail, d.forward = x :: tail ∧ (fairNext P n d).1 = .receiveForward x ∧
      (fairNext P n d).2.forward = tail) := by
  unfold fairNext
  cases hslot : n.unpair.1 with
  | zero =>
    dsimp only
    cases hfw : d.forward with
    | nil => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
    | cons x tail => exact Or.inr (Or.inr ⟨x, tail, rfl, rfl, rfl⟩)
  | succ m =>
    cases m with
    | zero =>
      dsimp only
      cases d.back with
      | nil => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
      | cons _ _ => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
    | succ k =>
      dsimp only
      split
      next h =>
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        rcases hspec.2.forward_cases_of_endpoint hspec.1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      next => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩

private theorem fairNext_back_cases (P : ConcreteProtocol S R M F B)
    (n : Nat) (d : ConcreteConfig S R F B) :
    ((fairNext P n d).2.back = d.back ∧ ∀ x, (fairNext P n d).1 ≠ .receiveBack x) ∨
    (∃ p, (fairNext P n d).2.back = d.back ++ [⟨d.clock, p⟩] ∧
      ∀ x, (fairNext P n d).1 ≠ .receiveBack x) ∨
    (∃ x tail, d.back = x :: tail ∧ (fairNext P n d).1 = .receiveBack x ∧
      (fairNext P n d).2.back = tail) := by
  unfold fairNext
  cases hslot : n.unpair.1 with
  | zero =>
    dsimp only
    cases d.forward with
    | nil => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
    | cons _ _ => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
  | succ m =>
    cases m with
    | zero =>
      dsimp only
      cases hbk : d.back with
      | nil => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩
      | cons x tail => exact Or.inr (Or.inr ⟨x, tail, rfl, rfl, rfl⟩)
    | succ k =>
      dsimp only
      split
      next h =>
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        rcases hspec.2.back_cases_of_endpoint hspec.1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      next => exact Or.inl ⟨rfl, fun _ h => nomatch h⟩

private noncomputable def suffixState (P : ConcreteProtocol S R M F B)
    (L : Nat) (c : ConcreteConfig S R F B) : Nat → ConcreteConfig S R F B
  | 0 => c
  | k + 1 => (fairNext P (L + k) (suffixState P L c k)).2

private noncomputable def extendFairState (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) (t : Nat) : ConcreteConfig S R F B :=
  if t ≤ pref.len then pref.state t
  else suffixState P pref.len (pref.state pref.len) (t - pref.len)

private noncomputable def extendFairAction (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) (t : Nat) : ConcreteAction M F B :=
  if t < pref.len then pref.action t
  else (fairNext P t (extendFairState P pref t)).1

private theorem extendFairState_suffix (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) (k : Nat) :
    extendFairState P pref (pref.len + k) =
      suffixState P pref.len (pref.state pref.len) k := by
  unfold extendFairState
  cases k with
  | zero =>
    rw [Nat.add_zero, ite_eq_left (Nat.le_refl _)]
    rfl
  | succ k =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Extend any concrete finite prefix to a full concrete infinite run by
running `fairNext` from `pref.len` onward. -/
noncomputable def extendFair (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) : ConcreteRun P where
  state := extendFairState P pref
  start := by
    unfold extendFairState
    rw [ite_eq_left (Nat.zero_le _)]
    exact pref.start
  action := extendFairAction P pref
  step t := by
    by_cases hlt : t < pref.len
    · have hle : t ≤ pref.len := Nat.le_of_lt hlt
      have hle' : t + 1 ≤ pref.len := hlt
      unfold extendFairState extendFairAction
      rw [ite_eq_left hle, ite_eq_left hlt, ite_eq_left hle']
      exact pref.step t hlt
    · have hge : pref.len ≤ t := Nat.le_of_not_lt hlt
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hact : extendFairAction P pref (pref.len + k) =
          (fairNext P (pref.len + k) (extendFairState P pref (pref.len + k))).1 :=
        ite_eq_right hlt
      have hnext : extendFairState P pref (pref.len + k + 1) =
          (fairNext P (pref.len + k) (extendFairState P pref (pref.len + k))).2 := by
        rw [Nat.add_assoc, extendFairState_suffix, suffixState, ← extendFairState_suffix]
      rw [hact, hnext]
      exact fairNext_step P (pref.len + k) (extendFairState P pref (pref.len + k))

private theorem extendFair_step_suffix (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) {t : Nat} (ht : pref.len ≤ t) :
    (extendFair P pref).action t = (fairNext P t ((extendFair P pref).state t)).1 ∧
    (extendFair P pref).state (t + 1) = (fairNext P t ((extendFair P pref).state t)).2 := by
  have hnotlt : ¬ t < pref.len := Nat.not_lt_of_ge ht
  refine ⟨ite_eq_right hnotlt, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  change extendFairState P pref (pref.len + k + 1) =
    (fairNext P (pref.len + k) (extendFairState P pref (pref.len + k))).2
  rw [Nat.add_assoc, extendFairState_suffix, suffixState, ← extendFairState_suffix]

private theorem extendFair_submitted_suffix (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) (k : Nat) :
    ((extendFair P pref).state (pref.len + k)).submitted =
      (pref.state pref.len).submitted := by
  induction k with
  | zero =>
    change (extendFairState P pref (pref.len + 0)).submitted = _
    rw [Nat.add_zero]
    have h : extendFairState P pref pref.len = pref.state pref.len :=
      ite_eq_left (Nat.le_refl _)
    rw [h]
  | succ k ih =>
    have hge : pref.len ≤ pref.len + k := Nat.le_add_right _ _
    have hst := (extendFair_step_suffix P pref hge).2
    rw [← Nat.add_assoc, hst, fairNext_submitted, ih]

/-- Extending any retaining concrete prefix with `extendFair` yields a concrete
weakly fair, causal, lossless, finitely-duplicating full execution. -/
theorem extendFair_fair (P : ConcreteProtocol S R M F B)
    (pref : ConcretePrefix P) (hret : pref.Retaining) :
    (extendFair P pref).Fair := by
  let e := extendFair P pref
  have htaskFair : ∀ τ k, (∀ n ≥ k, ConcreteEnabled P τ (e.state n)) →
      ∃ n ≥ k, P.task (e.action n) = some τ := by
    intro τ k hen
    let n := Nat.pair τ (max k pref.len)
    have hmax : max k pref.len ≤ n := Nat.right_le_pair _ _
    have hkn : k ≤ n := Nat.le_trans (Nat.le_max_left k pref.len) hmax
    have hLn : pref.len ≤ n := Nat.le_trans (Nat.le_max_right k pref.len) hmax
    have hslot : n.unpair.1 = τ := by simp [n]
    refine ⟨n, hkn, ?_⟩
    rw [(extendFair_step_suffix P pref hLn).1]
    exact fairNext_serves P n (e.state n) τ hslot (hen n hkn)
  have hfwStep : ∀ t ≥ pref.len,
      ((e.state (t + 1)).forward = (e.state t).forward ∧
        ∀ x, e.action t ≠ .receiveForward x) ∨
      (∃ p, (e.state (t + 1)).forward = (e.state t).forward ++ [⟨t, p⟩] ∧
        ∀ x, e.action t ≠ .receiveForward x) ∨
      (∃ x tail, (e.state t).forward = x :: tail ∧
        e.action t = .receiveForward x ∧ (e.state (t + 1)).forward = tail) := by
    intro t ht
    obtain ⟨hact, hst⟩ := extendFair_step_suffix P pref ht
    have h := fairNext_forward_cases P t (e.state t)
    rw [e.clock_eq t] at h
    rw [hact, hst]
    exact h
  have hbkStep : ∀ t ≥ pref.len,
      ((e.state (t + 1)).back = (e.state t).back ∧
        ∀ x, e.action t ≠ .receiveBack x) ∨
      (∃ p, (e.state (t + 1)).back = (e.state t).back ++ [⟨t, p⟩] ∧
        ∀ x, e.action t ≠ .receiveBack x) ∨
      (∃ x tail, (e.state t).back = x :: tail ∧
        e.action t = .receiveBack x ∧ (e.state (t + 1)).back = tail) := by
    intro t ht
    obtain ⟨hact, hst⟩ := extendFair_step_suffix P pref ht
    have h := fairNext_back_cases P t (e.state t)
    rw [e.clock_eq t] at h
    rw [hact, hst]
    exact h
  have hfwFair : ∀ s ≥ pref.len, (∀ t ≥ s, (e.state t).forward ≠ []) →
      ∃ t ≥ s, ∃ x, e.action t = .receiveForward x := by
    intro s _ hne
    have hen : ∀ t ≥ s, ConcreteEnabled P 0 (e.state t) := by
      intro t ht
      cases hfw : (e.state t).forward with
      | nil => exact absurd hfw (hne t ht)
      | cons occ tail =>
        obtain ⟨r', hr'⟩ := P.forwardEnabled (e.state t).receiver occ.body
        have htake : DataLink.Take occ (e.state t).forward tail := by
          rw [hfw]
          exact .remove [] tail
        exact ⟨.receiveForward occ,
          { e.state t with receiver := r', forward := tail, clock := (e.state t).clock + 1 },
          rfl, .receiveForward _ occ tail r' htake hr'⟩
    obtain ⟨t, hts, htask⟩ := htaskFair 0 s hen
    exact ⟨t, hts, action_of_task_zero htask⟩
  have hbkFair : ∀ s ≥ pref.len, (∀ t ≥ s, (e.state t).back ≠ []) →
      ∃ t ≥ s, ∃ x, e.action t = .receiveBack x := by
    intro s _ hne
    have hen : ∀ t ≥ s, ConcreteEnabled P 1 (e.state t) := by
      intro t ht
      cases hbk : (e.state t).back with
      | nil => exact absurd hbk (hne t ht)
      | cons occ tail =>
        obtain ⟨s', hs'⟩ := P.backEnabled (e.state t).sender occ.body
        have htake : DataLink.Take occ (e.state t).back tail := by
          rw [hbk]
          exact .remove [] tail
        exact ⟨.receiveBack occ,
          { e.state t with sender := s', back := tail, clock := (e.state t).clock + 1 },
          rfl, .receiveBack _ occ tail s' htake hs'⟩
    obtain ⟨t, hts, htask⟩ := htaskFair 1 s hen
    exact ⟨t, hts, action_of_task_one htask⟩
  refine ⟨htaskFair, fun t occ h => e.forward_causal h, fun t occ h => e.back_causal h,
    ?_, ?_, ?_, ?_⟩
  · intro t p hsend
    have hmem : ⟨t, p⟩ ∈ (e.state (t + 1)).forward := by
      simpa only [e.clock_eq t] using (e.step t).sendForward_mem hsend
    have hpending : ∃ s ≥ pref.len, t < s ∧ ⟨t, p⟩ ∈ (e.state s).forward := by
      by_cases hle : t + 1 ≤ pref.len
      · refine ⟨pref.len, Nat.le_refl _, by omega, ?_⟩
        have h1 : e.state (t + 1) = pref.state (t + 1) := ite_eq_left hle
        have h2 : e.state pref.len = pref.state pref.len := ite_eq_left (Nat.le_refl _)
        rw [h1] at hmem
        rw [h2]
        exact (pref.retaining_le hret (t + 1) hle).1 ⟨t, p⟩ hmem
      · exact ⟨t + 1, by omega, Nat.lt_succ_self t, hmem⟩
    obtain ⟨s, hsL, hts, hmemS⟩ := hpending
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmemS
    obtain ⟨u, hus, hrec⟩ :=
      fifo_eventually_received hfwStep hfwFair pre.length s pre suf hsL rfl hsplit
    exact ⟨u, by omega, hrec⟩
  · intro t p hsend
    have hmem : ⟨t, p⟩ ∈ (e.state (t + 1)).back := by
      simpa only [e.clock_eq t] using (e.step t).sendBack_mem hsend
    have hpending : ∃ s ≥ pref.len, t < s ∧ ⟨t, p⟩ ∈ (e.state s).back := by
      by_cases hle : t + 1 ≤ pref.len
      · refine ⟨pref.len, Nat.le_refl _, by omega, ?_⟩
        have h1 : e.state (t + 1) = pref.state (t + 1) := ite_eq_left hle
        have h2 : e.state pref.len = pref.state pref.len := ite_eq_left (Nat.le_refl _)
        rw [h1] at hmem
        rw [h2]
        exact (pref.retaining_le hret (t + 1) hle).2 ⟨t, p⟩ hmem
      · exact ⟨t + 1, by omega, Nat.lt_succ_self t, hmem⟩
    obtain ⟨s, hsL, hts, hmemS⟩ := hpending
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmemS
    obtain ⟨u, hus, hrec⟩ :=
      fifo_eventually_received hbkStep hbkFair pre.length s pre suf hsL rfl hsplit
    exact ⟨u, by omega, hrec⟩
  · intro occ
    exact fifo_finitely_received hfwStep
      (fun t x y hx hy => by rw [hx] at hy; cases hy; rfl)
      (fun t x hx => ((e.forward_wire_inv t).1 x hx).1)
      (fun t => (e.forward_wire_inv t).2)
      occ
  · intro occ
    exact fifo_finitely_received hbkStep
      (fun t x y hx hy => by rw [hx] at hy; cases hy; rfl)
      (fun t x hx => ((e.back_wire_inv t).1 x hx).1)
      (fun t => (e.back_wire_inv t).2)
      occ

end Scheduler

/-! ### Bridge to `BoundedHeader` and concrete impossibility corollary -/

section Bridge

private def nextForwardSupport [DecidableEq F] (support : Finset F) :
    ConcreteAction M F B → Finset F
  | .sendForward p => insert p support
  | _ => support

/-- Cumulative support of forward packets sent before step `n`. -/
def actionForwardSupport [DecidableEq F] (action : Nat → ConcreteAction M F B) :
    Nat → Finset F
  | 0 => ∅
  | t + 1 => nextForwardSupport (actionForwardSupport action t) (action t)

private def nextBackSupport [DecidableEq B] (support : Finset B) :
    ConcreteAction M F B → Finset B
  | .sendBack p => insert p support
  | _ => support

/-- Cumulative support of reverse packets sent before step `n`. -/
def actionBackSupport [DecidableEq B] (action : Nat → ConcreteAction M F B) :
    Nat → Finset B
  | 0 => ∅
  | t + 1 => nextBackSupport (actionBackSupport action t) (action t)

private theorem actionForwardSupport_congr [DecidableEq F]
    {a₁ a₂ : Nat → ConcreteAction M F B} {n : Nat}
    (h : ∀ t < n, a₁ t = a₂ t) :
    actionForwardSupport a₁ n = actionForwardSupport a₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actionForwardSupport]
    rw [h n (Nat.lt_succ_self n), ih fun t ht => h t (Nat.lt_succ_of_lt ht)]

private theorem actionBackSupport_congr [DecidableEq B]
    {a₁ a₂ : Nat → ConcreteAction M F B} {n : Nat}
    (h : ∀ t < n, a₁ t = a₂ t) :
    actionBackSupport a₁ n = actionBackSupport a₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actionBackSupport]
    rw [h n (Nat.lt_succ_self n), ih fun t ht => h t (Nat.lt_succ_of_lt ht)]

private theorem actionForwardSupport_snoc [DecidableEq F]
    {P : ConcreteProtocol S R M F B}
    (pref : ConcretePrefix P) (a : ConcreteAction M F B) (d : ConcreteConfig S R F B)
    (hstep : ConcreteStep P (pref.state pref.len) a d) :
    actionForwardSupport (pref.snoc a d hstep).action (pref.snoc a d hstep).len =
      nextForwardSupport (actionForwardSupport pref.action pref.len) a := by
  change actionForwardSupport _ (pref.len + 1) = _
  simp only [actionForwardSupport]
  have hlast : (pref.snoc a d hstep).action pref.len = a := ite_eq_right (Nat.lt_irrefl _)
  have hprev : actionForwardSupport (pref.snoc a d hstep).action pref.len =
      actionForwardSupport pref.action pref.len :=
    actionForwardSupport_congr fun t ht => ite_eq_left ht
  rw [hlast, hprev]

private theorem actionBackSupport_snoc [DecidableEq B]
    {P : ConcreteProtocol S R M F B}
    (pref : ConcretePrefix P) (a : ConcreteAction M F B) (d : ConcreteConfig S R F B)
    (hstep : ConcreteStep P (pref.state pref.len) a d) :
    actionBackSupport (pref.snoc a d hstep).action (pref.snoc a d hstep).len =
      nextBackSupport (actionBackSupport pref.action pref.len) a := by
  change actionBackSupport _ (pref.len + 1) = _
  simp only [actionBackSupport]
  have hlast : (pref.snoc a d hstep).action pref.len = a := ite_eq_right (Nat.lt_irrefl _)
  have hprev : actionBackSupport (pref.snoc a d hstep).action pref.len =
      actionBackSupport pref.action pref.len :=
    actionBackSupport_congr fun t ht => ite_eq_left ht
  rw [hlast, hprev]

private theorem mem_actionForwardSupport_of_send [DecidableEq F]
    {action : Nat → ConcreteAction M F B} {s t : Nat} {p : F}
    (hlt : s < t) (hsend : action s = .sendForward p) :
    p ∈ actionForwardSupport action t := by
  induction t with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ t ih =>
    simp only [actionForwardSupport]
    by_cases heq : s = t
    · subst heq
      rw [hsend]
      exact Finset.mem_insert_self p _
    · have hmem := ih (by omega)
      cases action t <;> simp [nextForwardSupport, hmem]

private theorem mem_actionBackSupport_of_send [DecidableEq B]
    {action : Nat → ConcreteAction M F B} {s t : Nat} {p : B}
    (hlt : s < t) (hsend : action s = .sendBack p) :
    p ∈ actionBackSupport action t := by
  induction t with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ t ih =>
    simp only [actionBackSupport]
    by_cases heq : s = t
    · subst heq
      rw [hsend]
      exact Finset.mem_insert_self p _
    · have hmem := ih (by omega)
      cases action t <;> simp [nextBackSupport, hmem]

private theorem toFinset_map_body_append {A : Type} [DecidableEq A]
    (l : List (DataLink.Occurrence A)) (t : Nat) (p : A) :
    ((l ++ [DataLink.Occurrence.mk t p]).map DataLink.Occurrence.body).toFinset = insert p (l.map (·.body)).toFinset := by
  ext x
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_toFinset,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert]
  exact or_comm

/-- Abstract `BoundedHeader.Config` induced by a concrete execution at step `t`,
using cumulative send support on both channels. -/
def ConcreteRun.toAbstractConfig [DecidableEq F] [DecidableEq B]
    {P : ConcreteProtocol S R M F B} (e : ConcreteRun P) (t : Nat) :
    Config S R F B where
  sender := (e.state t).sender
  receiver := (e.state t).receiver
  forward := actionForwardSupport e.action t
  back := actionBackSupport e.action t
  submitted := (e.state t).submitted
  delivered := (e.state t).delivered

private theorem ConcreteStep.toAbstract [DecidableEq F] [DecidableEq B]
    {P : ConcreteProtocol S R M F B}
    {c d : ConcreteConfig S R F B} {a : ConcreteAction M F B}
    {fw : Finset F} {bk : Finset B}
    (hstep : ConcreteStep P c a d)
    (hfw : ∀ occ, a = .receiveForward occ → occ.body ∈ fw)
    (hbk : ∀ occ, a = .receiveBack occ → occ.body ∈ bk) :
    Step P.toProtocol
      ⟨c.sender, c.receiver, fw, bk, c.submitted, c.delivered⟩
      a.toAbstract
      ⟨d.sender, d.receiver,
        nextForwardSupport fw a,
        nextBackSupport bk a,
        d.submitted, d.delivered⟩ := by
  cases hstep with
  | submit m s hs => exact .submit _ m s hs
  | emit m r hr => exact .emit _ m r hr
  | sendForward p s hs => exact .sendForward _ p s hs
  | receiveForward occ forward' r take hr =>
    exact .receiveForward _ occ.body r (hfw occ rfl) hr
  | sendBack p r hr => exact .sendBack _ p r hr
  | receiveBack occ back' s take hs =>
    exact .receiveBack _ occ.body s (hbk occ rfl) hs
  | senderLocal k s hs => exact .senderLocal _ s ⟨k, hs⟩
  | receiverLocal k r hr => exact .receiverLocal _ r ⟨k, hr⟩
  | idle => exact .idle _

/-- Project the suffix of a concrete run from cut `L` to a `BoundedHeader.RunFrom`. -/
def ConcreteRun.toRunFrom [DecidableEq F] [DecidableEq B]
    {P : ConcreteProtocol S R M F B} (e : ConcreteRun P)
    (L : Nat) {c : Config S R F B} (hstart : e.toAbstractConfig L = c) :
    RunFrom P.toProtocol c where
  state t := e.toAbstractConfig (L + t)
  start := by simpa only [Nat.add_zero] using hstart
  action t := (e.action (L + t)).toAbstract
  step t := by
    have hfw : ∀ occ, e.action (L + t) = .receiveForward occ →
        occ.body ∈ actionForwardSupport e.action (L + t) := fun occ h =>
      let ⟨hlt, hsend⟩ := e.forward_causal h
      mem_actionForwardSupport_of_send hlt hsend
    have hbk : ∀ occ, e.action (L + t) = .receiveBack occ →
        occ.body ∈ actionBackSupport e.action (L + t) := fun occ h =>
      let ⟨hlt, hsend⟩ := e.back_causal h
      mem_actionBackSupport_of_send hlt hsend
    have h := (e.step (L + t)).toAbstract hfw hbk
    rw [← Nat.add_assoc]
    exact h

/-- Realize any abstract reachable configuration as the end of a retaining
concrete finite prefix, tagging every receive (including hostile duplicate
replays) with an actual earlier send occurrence and retaining all sends. -/
theorem realize_prefix [DecidableEq F] [DecidableEq B]
    (P : ConcreteProtocol S R M F B) {c : Config S R F B}
    (hc : Reachable P.toProtocol c) :
    ∃ pref : ConcretePrefix P,
      pref.Retaining ∧
      (pref.state pref.len).sender = c.sender ∧
      (pref.state pref.len).receiver = c.receiver ∧
      ((pref.state pref.len).forward.map (·.body)).toFinset = c.forward ∧
      ((pref.state pref.len).back.map (·.body)).toFinset = c.back ∧
      actionForwardSupport pref.action pref.len = c.forward ∧
      actionBackSupport pref.action pref.len = c.back ∧
      (pref.state pref.len).submitted = c.submitted ∧
      (pref.state pref.len).delivered = c.delivered := by
  induction hc with
  | nil =>
    refine ⟨⟨0, fun _ => P.initial, fun _ => .idle, rfl, fun _ h => nomatch h⟩,
      (fun _ h => nomatch h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @snoc d e a prior last ih =>
    obtain ⟨pref, hret, hsender, hrecv, hfw, hbk, hfwSup, hbkSup, hsub, hdel⟩ := ih
    let st := pref.state pref.len
    cases last with
    | submit m s hs =>
      let d' : ConcreteConfig S R F B :=
        { st with sender := s, clock := st.clock + 1, submitted := st.submitted + 1 }
      have hstep : ConcreteStep P st (.submit m) d' :=
        .submit st m s (hsender.symm ▸ hs)
      refine ⟨pref.snoc (.submit m) d' hstep,
        pref.snoc_retaining hret (.submit m) d' hstep (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hrecv
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact congrArg (· + 1) hsub
      · rw [pref.snoc_last]; exact hdel
    | emit m r hr =>
      let d' : ConcreteConfig S R F B :=
        { st with receiver := r, clock := st.clock + 1, delivered := st.delivered + 1 }
      have hstep : ConcreteStep P st (.emit m) d' :=
        .emit st m r (hrecv.symm ▸ hr)
      refine ⟨pref.snoc (.emit m) d' hstep,
        pref.snoc_retaining hret (.emit m) d' hstep (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]; exact hsender
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact congrArg (· + 1) hdel
    | sendForward p s hs =>
      let d' : ConcreteConfig S R F B :=
        { st with sender := s, forward := st.forward ++ [⟨st.clock, p⟩], clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.sendForward p) d' :=
        .sendForward st p s (hsender.symm ▸ hs)
      refine ⟨pref.snoc (.sendForward p) d' hstep,
        pref.snoc_retaining hret (.sendForward p) d' hstep
          (fun _ h => List.mem_append.mpr (Or.inl h)) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hrecv
      · rw [pref.snoc_last]
        dsimp only [d']
        rw [toFinset_map_body_append, hfw]
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc, hfwSup]
        rfl
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | receiveForward p r hp hr =>
      have hmemMap : p ∈ st.forward.map (·.body) :=
        List.mem_toFinset.mp (hfw.symm ▸ hp)
      obtain ⟨occ, hmem, hbody⟩ := List.mem_map.mp hmemMap
      let d' : ConcreteConfig S R F B := { st with receiver := r, clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.receiveForward occ) d' :=
        .receiveForward st occ st.forward r (retain_copy hmem)
          (hbody.symm ▸ hrecv.symm ▸ hr)
      refine ⟨pref.snoc (.receiveForward occ) d' hstep,
        pref.snoc_retaining hret (.receiveForward occ) d' hstep
          (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]; exact hsender
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | sendBack p r hr =>
      let d' : ConcreteConfig S R F B :=
        { st with receiver := r, back := st.back ++ [⟨st.clock, p⟩], clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.sendBack p) d' :=
        .sendBack st p r (hrecv.symm ▸ hr)
      refine ⟨pref.snoc (.sendBack p) d' hstep,
        pref.snoc_retaining hret (.sendBack p) d' hstep
          (fun _ h => h) (fun _ h => List.mem_append.mpr (Or.inl h)),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]; exact hsender
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]
        dsimp only [d']
        rw [toFinset_map_body_append, hbk]
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc, hbkSup]
        rfl
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | receiveBack p s hp hs =>
      have hmemMap : p ∈ st.back.map (·.body) :=
        List.mem_toFinset.mp (hbk.symm ▸ hp)
      obtain ⟨occ, hmem, hbody⟩ := List.mem_map.mp hmemMap
      let d' : ConcreteConfig S R F B := { st with sender := s, clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.receiveBack occ) d' :=
        .receiveBack st occ st.back s (retain_copy hmem)
          (hbody.symm ▸ hsender.symm ▸ hs)
      refine ⟨pref.snoc (.receiveBack occ) d' hstep,
        pref.snoc_retaining hret (.receiveBack occ) d' hstep
          (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hrecv
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | senderLocal s hloc =>
      obtain ⟨k, hk⟩ := hloc
      let d' : ConcreteConfig S R F B := { st with sender := s, clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.senderLocal k) d' :=
        .senderLocal st k s (hsender.symm ▸ hk)
      refine ⟨pref.snoc (.senderLocal k) d' hstep,
        pref.snoc_retaining hret (.senderLocal k) d' hstep (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hrecv
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | receiverLocal r hloc =>
      obtain ⟨k, hk⟩ := hloc
      let d' : ConcreteConfig S R F B := { st with receiver := r, clock := st.clock + 1 }
      have hstep : ConcreteStep P st (.receiverLocal k) d' :=
        .receiverLocal st k r (hrecv.symm ▸ hk)
      refine ⟨pref.snoc (.receiverLocal k) d' hstep,
        pref.snoc_retaining hret (.receiverLocal k) d' hstep (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]; exact hsender
      · rw [pref.snoc_last]
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel
    | idle =>
      let d' : ConcreteConfig S R F B := { st with clock := st.clock + 1 }
      have hstep : ConcreteStep P st .idle d' := .idle st
      refine ⟨pref.snoc .idle d' hstep,
        pref.snoc_retaining hret .idle d' hstep (fun _ h => h) (fun _ h => h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [pref.snoc_last]; exact hsender
      · rw [pref.snoc_last]; exact hrecv
      · rw [pref.snoc_last]; exact hfw
      · rw [pref.snoc_last]; exact hbk
      · rw [actionForwardSupport_snoc]; exact hfwSup
      · rw [actionBackSupport_snoc]; exact hbkSup
      · rw [pref.snoc_last]; exact hsub
      · rw [pref.snoc_last]; exact hdel

/-- Concrete fair-continuation theorem: every abstract reachable configuration
`c` occurs at some cut `L` of a full concrete fair execution (weakly fair on all
countable endpoint tasks and both physical wires, causal, lossless, and finitely
duplicating) that adds either `0` or `1` submissions from `L` onward. -/
theorem lossless_finitely_duplicating_fair_extension [DecidableEq F] [DecidableEq B]
    (P : ConcreteProtocol S R M F B) (m₀ : M)
    {c : Config S R F B} (hc : Reachable P.toProtocol c) (added : Fin 2) :
    ∃ (e : ConcreteRun P) (L : Nat),
      e.Fair ∧
      e.toAbstractConfig L = c ∧
      (∀ t, (e.state (L + t)).submitted ≤ c.submitted + added.val) ∧
      ∃ t, (e.state (L + t)).submitted = c.submitted + added.val := by
  obtain ⟨pref, hret, hsender, hrecv, _, _, hfwSup, hbkSup, hsub, hdel⟩ :=
    realize_prefix P hc
  rcases added with ⟨k, hk⟩
  cases k with
  | zero =>
    let e := extendFair P pref
    refine ⟨e, pref.len, extendFair_fair P pref hret, ?_, ?_, ?_⟩
    · cases c with
      | mk cs cr cf cb csub cdel =>
        simp only [ConcreteRun.toAbstractConfig, Config.mk.injEq]
        have hst : e.state pref.len = pref.state pref.len :=
          ite_eq_left (Nat.le_refl _)
        have hfwE : actionForwardSupport e.action pref.len =
            actionForwardSupport pref.action pref.len :=
          actionForwardSupport_congr fun t ht => ite_eq_left ht
        have hbkE : actionBackSupport e.action pref.len =
            actionBackSupport pref.action pref.len :=
          actionBackSupport_congr fun t ht => ite_eq_left ht
        rw [hst, hfwE, hbkE]
        exact ⟨hsender, hrecv, hfwSup, hbkSup, hsub, hdel⟩
    · intro t
      have hsubEq : (e.state (pref.len + t)).submitted = (pref.state pref.len).submitted :=
        extendFair_submitted_suffix P pref t
      dsimp only
      omega
    · refine ⟨0, ?_⟩
      have hsubEq : (e.state (pref.len + 0)).submitted = (pref.state pref.len).submitted :=
        extendFair_submitted_suffix P pref 0
      dsimp only
      omega
  | succ k =>
    cases k with
    | zero =>
      let st := pref.state pref.len
      obtain ⟨s', hs'⟩ := P.submitEnabled st.sender m₀
      let d₁ : ConcreteConfig S R F B :=
        { st with sender := s', clock := st.clock + 1, submitted := st.submitted + 1 }
      have hstep₁ : ConcreteStep P st (.submit m₀) d₁ := .submit st m₀ s' hs'
      let pref₁ := pref.snoc (.submit m₀) d₁ hstep₁
      have hret₁ : pref₁.Retaining :=
        pref.snoc_retaining hret (.submit m₀) d₁ hstep₁ (fun _ h => h) (fun _ h => h)
      let e := extendFair P pref₁
      have hstL : e.state pref.len = st := by
        have h1 : e.state pref.len = pref₁.state pref.len :=
          ite_eq_left (Nat.le_succ pref.len)
        have h2 : pref₁.state pref.len = st := ite_eq_left (Nat.le_refl pref.len)
        rw [h1, h2]
      refine ⟨e, pref.len, extendFair_fair P pref₁ hret₁, ?_, ?_, ?_⟩
      · cases c with
        | mk cs cr cf cb csub cdel =>
          simp only [ConcreteRun.toAbstractConfig, Config.mk.injEq]
          have hfwE : actionForwardSupport e.action pref.len =
              actionForwardSupport pref.action pref.len :=
            actionForwardSupport_congr fun t ht => by
              have h1 : e.action t = pref₁.action t := ite_eq_left (Nat.lt_succ_of_lt ht)
              have h2 : pref₁.action t = pref.action t := ite_eq_left ht
              rw [h1, h2]
          have hbkE : actionBackSupport e.action pref.len =
              actionBackSupport pref.action pref.len :=
            actionBackSupport_congr fun t ht => by
              have h1 : e.action t = pref₁.action t := ite_eq_left (Nat.lt_succ_of_lt ht)
              have h2 : pref₁.action t = pref.action t := ite_eq_left ht
              rw [h1, h2]
          rw [hstL, hfwE, hbkE]
          exact ⟨hsender, hrecv, hfwSup, hbkSup, hsub, hdel⟩
      · intro t
        cases t with
        | zero =>
          rw [Nat.add_zero, hstL]
          dsimp only [st]
          omega
        | succ t =>
          have hidx : pref.len + (t + 1) = pref₁.len + t := by
            change pref.len + (t + 1) = (pref.len + 1) + t
            omega
          rw [hidx, extendFair_submitted_suffix P pref₁ t, pref.snoc_last]
          dsimp only [d₁, st]
          omega
      · refine ⟨1, ?_⟩
        have hidx : pref.len + 1 = pref₁.len + 0 := by
          change pref.len + 1 = (pref.len + 1) + 0
          omega
        rw [hidx, extendFair_submitted_suffix P pref₁ 0, pref.snoc_last]
        dsimp only [d₁, st]
        omega
    | succ _ => omega

/-- Lossless finitely-duplicating concrete fair-continuation corollary of
`duplicating_reordering_impossible_on_fair_runs`: no protocol with finite
forward alphabet, arbitrary reverse alphabet, nondeterministic independent
input-enabled endpoints, and countably many local tasks can satisfy delivery
liveness and count safety on all concrete weakly fair, causal, lossless,
finitely duplicating executions. -/
theorem lossless_bounded_header_impossible [Fintype F] [hm : Nonempty M]
    (P : ConcreteProtocol S R M F B)
    (liveDelivery : ∀ e : ConcreteRun P, e.Fair →
      ∀ t, ∃ u ≥ t, (e.state t).submitted ≤ (e.state u).delivered)
    (liveSafety : ∀ e : ConcreteRun P, e.Fair →
      ∀ t, (e.state t).delivered ≤ (e.state t).submitted) : False := by
  classical
  obtain ⟨m₀⟩ := hm
  let Fair : ∀ {c : Config S R F B}, RunFrom P.toProtocol c → Prop :=
    fun r => ∃ (e : ConcreteRun P) (L : Nat),
      e.Fair ∧ ∀ t, r.state t = e.toAbstractConfig (L + t)
  refine duplicating_reordering_impossible_on_fair_runs P.toProtocol Fair ?_ ?_ ?_
  · intro c hc added
    obtain ⟨e, L, hfair, hstart, hle, t, heq⟩ := lossless_finitely_duplicating_fair_extension P m₀ hc added
    refine ⟨e.toRunFrom L hstart, ⟨e, L, hfair, fun _ => rfl⟩, ?_, ?_⟩
    · intro u
      exact hle u
    · exact ⟨t, heq⟩
  · intro c _ r ⟨e, L, hfair, hproj⟩ t
    obtain ⟨u', hu', hdel⟩ := liveDelivery e hfair (L + t)
    refine ⟨u' - L, by omega, ?_⟩
    have hadd : L + (u' - L) = u' := by omega
    rw [hproj t, hproj (u' - L), hadd]
    exact hdel
  · intro c _ r ⟨e, L, hfair, hproj⟩ t
    rw [hproj t]
    exact liveSafety e hfair (L + t)

end Bridge

end Concrete

end DistributedAlgorithms.IOA.BoundedHeader
