import DistributedAlgorithms.IOA.ReorderingEfficiency
import DistributedAlgorithms.IOA.BoundedHeaderConcrete

/-!
# Strong loss limitation (SLL) and finite-loss continuation

This module instantiates `ReorderingEfficiency.FairService` for concrete
protocols (`BoundedHeader.ConcreteProtocol`) running over nonduplicating
reordering wires with:

* weak fairness for all countably many locally controlled endpoint tasks
  (indexed by `ConcreteProtocol.endpointTask`), and
* per-packet strong loss limitation (SLL) in both directions: every packet
  value sent cofinally on a wire must be received cofinally.

Without assuming reachability, safety, progress, or bounded state/channel
storage, we construct for every cut `c` a no-submission fresh execution from
`c.withoutForward` whose framed lift with `c.forward` retained is SLL-fair.
Combining this continuation with count safety and progress on SLL-fair runs
yields `textbook_no_uniform_recovery_on_sll_runs` (Lynch Theorem 22.11, §22.4.3).
-/

namespace DistributedAlgorithms.IOA.ReorderingEfficiency

open BoundedHeader (Action ConcreteAction ConcreteProtocol)

/-- Elementary diagonal schedule on `Nat` visiting every natural number cofinally. -/
private def slotOf (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => if m % 2 = 0 then 0 else slotOf (m / 2) + 1
termination_by n
decreasing_by omega

private theorem slotOf_odd (k : Nat) : slotOf (2 * k + 1) = 0 := by
  unfold slotOf
  have h : (2 * k) % 2 = 0 := by omega
  simp [h]

private theorem slotOf_even_succ (k : Nat) : slotOf (2 * k + 2) = slotOf k + 1 := by
  have heq : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [heq]
  conv_lhs => unfold slotOf
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

private theorem slotOf_cofinal (k start : Nat) : ∃ t, start ≤ t ∧ slotOf t = k := by
  induction k generalizing start with
  | zero =>
      exact ⟨2 * start + 1, by omega, slotOf_odd start⟩
  | succ k ih =>
      obtain ⟨t, ht, hslot⟩ := ih start
      exact ⟨2 * t + 2, by omega, by rw [slotOf_even_succ, hslot]⟩

private def listAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listAt as n

private theorem listAt_complete {α : Type} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ n, listAt l n = some x := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := ih hmem
        exact ⟨n + 1, hn⟩

private theorem exists_complete_list (α : Type) [Fintype α] :
    ∃ l : List α, ∀ x : α, x ∈ l := by
  have h : ∃ m : Multiset α, ∀ x : α, x ∈ m :=
    ⟨(Finset.univ : Finset α).val, fun x => Finset.mem_univ x⟩
  obtain ⟨m, hm⟩ := h
  revert hm
  refine Quot.inductionOn m (fun l hl => ⟨l, ?_⟩)
  intro x
  exact hl x

private theorem exists_enum_of_fintype (α : Type) [Fintype α] :
    ∃ e : Nat → Option α, ∀ x : α, ∃ n, e n = some x := by
  obtain ⟨l, hl⟩ := exists_complete_list α
  exact ⟨listAt l, fun x => listAt_complete (hl x)⟩

/-- Step label for the nonduplicating count-channel model: like
`BoundedHeader.Action`, except local endpoint steps retain their countable
event index so `ConcreteProtocol.endpointTask` is recovered faithfully without
inventing send timestamps for wire receives. -/
inductive LabelledAction (M F B : Type)
  | submit (m : M)
  | emit (m : M)
  | sendForward (p : F)
  | receiveForward (p : F)
  | sendBack (p : B)
  | receiveBack (p : B)
  | senderLocal (event : Nat)
  | receiverLocal (event : Nat)
  | idle

def LabelledAction.toAbstract {M F B : Type} : LabelledAction M F B → Action M F B
  | .submit m => .submit m
  | .emit m => .emit m
  | .sendForward p => .sendForward p
  | .receiveForward p => .receiveForward p
  | .sendBack p => .sendBack p
  | .receiveBack p => .receiveBack p
  | .senderLocal _ => .senderLocal
  | .receiverLocal _ => .receiverLocal
  | .idle => .idle

/-- Task assignment for locally controlled endpoint actions only.
Application inputs (`submit`), channel receives, and `idle` steps never count
as performing an endpoint task. -/
def endpointTaskOf {S R M F B : Type} (P : ConcreteProtocol S R M F B) :
    LabelledAction M F B → Option Nat
  | .emit m => some (P.endpointTask (.emit m))
  | .sendForward p => some (P.endpointTask (.sendForward p))
  | .sendBack p => some (P.endpointTask (.sendBack p))
  | .senderLocal k => some (P.endpointTask (.senderLocal k))
  | .receiverLocal k => some (P.endpointTask (.receiverLocal k))
  | .submit _ | .receiveForward _ | .receiveBack _ | .idle => none

/-- Scheduling slots covering all countably many endpoint tasks (`Nat`)
and all packet values on both wires (`F` and `B`). -/
private inductive Slot (F B : Type)
  | endpoint (τ : Nat)
  | forward (p : F)
  | back (p : B)
  | noop

private def decodeSlot {F B : Type} (eF : Nat → Option F) (eB : Nat → Option B)
    (code : Nat) : Slot F B :=
  match code % 3 with
  | 0 => .endpoint (code / 3)
  | 1 => match eF (code / 3) with
         | some p => .forward p
         | none => .noop
  | _ => match eB (code / 3) with
         | some p => .back p
         | none => .noop

private theorem decodeSlot_endpoint {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B) (τ : Nat) :
    decodeSlot eF eB (3 * τ) = .endpoint τ := by
  have hmod : (3 * τ) % 3 = 0 := by omega
  have hdiv : (3 * τ) / 3 = τ := by omega
  simp [decodeSlot, hmod, hdiv]

private theorem decodeSlot_forward {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B)
    {n : Nat} {p : F} (h : eF n = some p) :
    decodeSlot eF eB (3 * n + 1) = .forward p := by
  have hmod : (3 * n + 1) % 3 = 1 := by omega
  have hdiv : (3 * n + 1) / 3 = n := by omega
  simp [decodeSlot, hmod, hdiv, h]

private theorem decodeSlot_back {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B)
    {n : Nat} {p : B} (h : eB n = some p) :
    decodeSlot eF eB (3 * n + 2) = .back p := by
  have hmod : (3 * n + 2) % 3 = 2 := by omega
  have hdiv : (3 * n + 2) / 3 = n := by omega
  simp [decodeSlot, hmod, hdiv, h]

private def scheduleSlot {F B : Type} (eF : Nat → Option F) (eB : Nat → Option B)
    (t : Nat) : Slot F B :=
  decodeSlot eF eB (slotOf t)

private theorem scheduleSlot_endpoint_cofinal {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B) (τ start : Nat) :
    ∃ t, start ≤ t ∧ scheduleSlot eF eB t = .endpoint τ := by
  obtain ⟨t, ht, hslot⟩ := slotOf_cofinal (3 * τ) start
  exact ⟨t, ht, by simp [scheduleSlot, hslot, decodeSlot_endpoint]⟩

private theorem scheduleSlot_forward_cofinal {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B)
    (heF : ∀ p : F, ∃ n, eF n = some p) (p : F) (start : Nat) :
    ∃ t, start ≤ t ∧ scheduleSlot eF eB t = .forward p := by
  obtain ⟨n, hn⟩ := heF p
  obtain ⟨t, ht, hslot⟩ := slotOf_cofinal (3 * n + 1) start
  exact ⟨t, ht, by simp [scheduleSlot, hslot, decodeSlot_forward eF eB hn]⟩

private theorem scheduleSlot_back_cofinal {F B : Type}
    (eF : Nat → Option F) (eB : Nat → Option B)
    (heB : ∀ p : B, ∃ n, eB n = some p) (p : B) (start : Nat) :
    ∃ t, start ≤ t ∧ scheduleSlot eF eB t = .back p := by
  obtain ⟨n, hn⟩ := heB p
  obtain ⟨t, ht, hslot⟩ := slotOf_cofinal (3 * n + 2) start
  exact ⟨t, ht, by simp [scheduleSlot, hslot, decodeSlot_back eF eB hn]⟩

private theorem update_add {F : Type} [DecidableEq F] (a b : F → Nat) (p : F) (n m : Nat)
    (h : m = n + b p) :
    (fun q => Function.update a p n q + b q) =
      Function.update (fun q => a q + b q) p m := by
  funext q
  by_cases eq : q = p
  · subst q
    simp [h]
  · simp [Function.update_of_ne eq]

section

variable {S R M F B : Type} [DecidableEq F] [DecidableEq B]

/-- Nonduplicating count-channel transitions decorated with local endpoint
action indices. -/
inductive LabelledStep (P : ConcreteProtocol S R M F B) :
    Config S R F B → LabelledAction M F B → Config S R F B → Prop
  | submit (c) (m : M) (s) : P.submit c.sender m s →
      LabelledStep P c (.submit m) { c with sender := s, submitted := c.submitted + 1 }
  | emit (c) (m : M) (r) : P.emit c.receiver m r →
      LabelledStep P c (.emit m) { c with receiver := r, delivered := c.delivered + 1 }
  | sendForward (c) (p : F) (s) : P.sendForward c.sender p s →
      LabelledStep P c (.sendForward p)
        { c with sender := s, forward := Function.update c.forward p (c.forward p + 1) }
  | receiveForward (c) (p : F) (r) : 0 < c.forward p →
      P.receiveForward c.receiver p r → LabelledStep P c (.receiveForward p)
        { c with receiver := r, forward := Function.update c.forward p (c.forward p - 1) }
  | sendBack (c) (p : B) (r) : P.sendBack c.receiver p r →
      LabelledStep P c (.sendBack p)
        { c with receiver := r, back := Function.update c.back p (c.back p + 1) }
  | receiveBack (c) (p : B) (s) : 0 < c.back p →
      P.receiveBack c.sender p s → LabelledStep P c (.receiveBack p)
        { c with sender := s, back := Function.update c.back p (c.back p - 1) }
  | senderLocal (c) (k : Nat) (s) : P.senderLocal c.sender k s →
      LabelledStep P c (.senderLocal k) { c with sender := s }
  | receiverLocal (c) (k : Nat) (r) : P.receiverLocal c.receiver k r →
      LabelledStep P c (.receiverLocal k) { c with receiver := r }
  | idle (c) : LabelledStep P c .idle c

theorem LabelledStep.toStep {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {a : LabelledAction M F B} (h : LabelledStep P c a d) :
    Step P.toProtocol c a.toAbstract d := by
  cases h with
  | submit m s hs => exact .submit _ m s hs
  | emit m r hr => exact .emit _ m r hr
  | sendForward p s hs => exact .sendForward _ p s hs
  | receiveForward p r pos hr => exact .receiveForward _ p r pos hr
  | sendBack p r hs => exact .sendBack _ p r hs
  | receiveBack p s pos hs => exact .receiveBack _ p s pos hs
  | senderLocal k s hs => exact .senderLocal _ s ⟨k, hs⟩
  | receiverLocal k r hr => exact .receiverLocal _ r ⟨k, hr⟩
  | idle => exact .idle _

theorem LabelledStep.retain {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {a : LabelledAction M F B} (h : LabelledStep P c a d) (reserve : F → Nat) :
    LabelledStep P (c.retain reserve) a (d.retain reserve) := by
  cases h with
  | sendForward p s send =>
      have eq := update_add c.forward reserve p (c.forward p + 1)
        (c.forward p + reserve p + 1) (by omega)
      simpa only [Config.retain, eq] using
        (LabelledStep.sendForward (P := P) (c.retain reserve) p s send)
  | receiveForward p r pos recv =>
      have eq := update_add c.forward reserve p (c.forward p - 1)
        (c.forward p + reserve p - 1) (by omega)
      simpa only [Config.retain, eq] using
        (LabelledStep.receiveForward (P := P) (c.retain reserve) p r
          (show 0 < c.forward p + reserve p by omega) recv)
  | submit m s hs => exact .submit _ m s hs
  | emit m r hr => exact .emit _ m r hr
  | sendBack p r hs => exact .sendBack _ p r hs
  | receiveBack p s hav hs => exact .receiveBack _ p s hav hs
  | senderLocal k s hs => exact .senderLocal _ k s hs
  | receiverLocal k r hr => exact .receiverLocal _ k r hr
  | idle => exact .idle _

theorem LabelledStep.submitted_eq_of_ne_submit {P : ConcreteProtocol S R M F B}
    {c d : Config S R F B} {a : LabelledAction M F B}
    (h : LabelledStep P c a d) (hns : ∀ m, a ≠ .submit m) :
    d.submitted = c.submitted := by
  cases h with
  | submit m _ _ => exact absurd rfl (hns m)
  | _ => rfl

theorem LabelledStep.forward_pos_of_send {P : ConcreteProtocol S R M F B}
    {c d : Config S R F B} {p : F}
    (h : LabelledStep P c (.sendForward p) d) :
    0 < d.forward p := by
  cases h with
  | sendForward _ _ _ => simp

theorem LabelledStep.back_pos_of_send {P : ConcreteProtocol S R M F B}
    {c d : Config S R F B} {p : B}
    (h : LabelledStep P c (.sendBack p) d) :
    0 < d.back p := by
  cases h with
  | sendBack _ _ _ => simp

theorem LabelledStep.forward_le_of_ne_receive {P : ConcreteProtocol S R M F B}
    {c d : Config S R F B} {a : LabelledAction M F B} {p : F}
    (h : LabelledStep P c a d) (hne : a ≠ .receiveForward p) :
    c.forward p ≤ d.forward p := by
  cases h with
  | sendForward q s _ =>
      by_cases eq : p = q
      · subst eq; simp
      · simp [Function.update_of_ne eq]
  | receiveForward q r _ _ =>
      have eq : p ≠ q := fun h => hne (by rw [h])
      simp [Function.update_of_ne eq]
  | _ => exact Nat.le_refl _

theorem LabelledStep.back_le_of_ne_receive {P : ConcreteProtocol S R M F B}
    {c d : Config S R F B} {a : LabelledAction M F B} {p : B}
    (h : LabelledStep P c a d) (hne : a ≠ .receiveBack p) :
    c.back p ≤ d.back p := by
  cases h with
  | sendBack q r _ =>
      by_cases eq : p = q
      · subst eq; simp
      · simp [Function.update_of_ne eq]
  | receiveBack q s _ _ =>
      have eq : p ≠ q := fun h => hne (by rw [h])
      simp [Function.update_of_ne eq]
  | _ => exact Nat.le_refl _

/-- An infinite execution of the nonduplicating count-channel system whose
actions retain local endpoint event indices. -/
structure LabelledRunFrom (P : ConcreteProtocol S R M F B) (c : Config S R F B) where
  state : Nat → Config S R F B
  event : Nat → LabelledAction M F B
  start : state 0 = c
  step : ∀ t, LabelledStep P (state t) (event t) (state (t + 1))

def LabelledRunFrom.toRunFrom {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    (r : LabelledRunFrom P c) : RunFrom P.toProtocol c where
  state := r.state
  event t := (r.event t).toAbstract
  start := r.start
  step t := (r.step t).toStep

def LabelledRunFrom.retain {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    (r : LabelledRunFrom P c) (reserve : F → Nat) :
    LabelledRunFrom P (c.retain reserve) where
  state t := (r.state t).retain reserve
  event := r.event
  start := congrArg (·.retain reserve) r.start
  step t := (r.step t).retain reserve

theorem LabelledRunFrom.toRunFrom_retain {P : ConcreteProtocol S R M F B}
    {c : Config S R F B} (r : LabelledRunFrom P c) (reserve : F → Nat) :
    (r.retain reserve).toRunFrom = r.toRunFrom.retain P.toProtocol reserve :=
  rfl

/-- Endpoint task `τ` is enabled at `c` when some locally controlled endpoint
action assigned to `τ` can take a step from `c`. -/
def EndpointTaskEnabled (P : ConcreteProtocol S R M F B) (c : Config S R F B) (τ : Nat) : Prop :=
  ∃ a d, endpointTaskOf P a = some τ ∧ LabelledStep P c a d

/-- Endpoint task enabledness depends only on the endpoint states, not on the
wire counts or service counters. -/
theorem endpointTaskEnabled_iff_local (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (τ : Nat) :
    EndpointTaskEnabled P c τ ↔
      (∃ m r, P.endpointTask (.emit m) = τ ∧ P.emit c.receiver m r) ∨
      (∃ p s, P.endpointTask (.sendForward p) = τ ∧ P.sendForward c.sender p s) ∨
      (∃ p r, P.endpointTask (.sendBack p) = τ ∧ P.sendBack c.receiver p r) ∨
      (∃ k s, P.endpointTask (.senderLocal k) = τ ∧ P.senderLocal c.sender k s) ∨
      (∃ k r, P.endpointTask (.receiverLocal k) = τ ∧ P.receiverLocal c.receiver k r) := by
  constructor
  · rintro ⟨a, d, htask, hstep⟩
    cases hstep with
    | emit m r hr =>
        exact Or.inl ⟨m, r, Option.some.inj htask, hr⟩
    | sendForward p s hs =>
        exact Or.inr (Or.inl ⟨p, s, Option.some.inj htask, hs⟩)
    | sendBack p r hs =>
        exact Or.inr (Or.inr (Or.inl ⟨p, r, Option.some.inj htask, hs⟩))
    | senderLocal k s hs =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, s, Option.some.inj htask, hs⟩)))
    | receiverLocal k r hr =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, r, Option.some.inj htask, hr⟩)))
    | submit _ _ _ => simp [endpointTaskOf] at htask
    | receiveForward _ _ _ _ => simp [endpointTaskOf] at htask
    | receiveBack _ _ _ _ => simp [endpointTaskOf] at htask
    | idle => simp [endpointTaskOf] at htask
  · rintro (⟨m, r, htask, hr⟩ | ⟨p, s, htask, hs⟩ | ⟨p, r, htask, hs⟩ |
      ⟨k, s, htask, hs⟩ | ⟨k, r, htask, hr⟩)
    · exact ⟨.emit m, { c with receiver := r, delivered := c.delivered + 1 },
        congrArg some htask, .emit c m r hr⟩
    · exact ⟨.sendForward p,
        { c with sender := s, forward := Function.update c.forward p (c.forward p + 1) },
        congrArg some htask, .sendForward c p s hs⟩
    · exact ⟨.sendBack p,
        { c with receiver := r, back := Function.update c.back p (c.back p + 1) },
        congrArg some htask, .sendBack c p r hs⟩
    · exact ⟨.senderLocal k, { c with sender := s },
        congrArg some htask, .senderLocal c k s hs⟩
    · exact ⟨.receiverLocal k, { c with receiver := r },
        congrArg some htask, .receiverLocal c k r hr⟩

theorem endpointTaskEnabled_retain (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (reserve : F → Nat) (τ : Nat) :
    EndpointTaskEnabled P (c.retain reserve) τ ↔ EndpointTaskEnabled P c τ := by
  simp only [endpointTaskEnabled_iff_local, Config.retain]

/-- Weak fairness for all countably many endpoint tasks: from any point in the
run, every task `τ` is either later disabled or later executed by a locally
controlled endpoint action in task `τ`. -/
def EndpointWeakFair (P : ConcreteProtocol S R M F B) {c : Config S R F B}
    (r : LabelledRunFrom P c) : Prop :=
  ∀ τ start, ∃ t, start ≤ t ∧
    (¬ EndpointTaskEnabled P (r.state t) τ ∨ endpointTaskOf P (r.event t) = some τ)

/-- Equivalent "persistently enabled implies executed cofinally" form of weak
fairness for endpoint task `τ`. -/
theorem EndpointWeakFair.cofinal_of_eventually_enabled
    {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    {r : LabelledRunFrom P c} (hwf : EndpointWeakFair P r) (τ : Nat)
    {k : Nat} (hen : ∀ t, k ≤ t → EndpointTaskEnabled P (r.state t) τ) :
    DataLink.Cofinal (fun t => endpointTaskOf P (r.event t) = some τ) := by
  intro start
  obtain ⟨t, ht, h⟩ := hwf τ (start + k)
  cases h with
  | inl hdis => exact absurd (hen t (by omega)) hdis
  | inr hact => exact ⟨t, by omega, hact⟩

/-- Per-packet strong loss limitation on the forward wire. -/
def ForwardSLL (P : ConcreteProtocol S R M F B) {c : Config S R F B}
    (r : LabelledRunFrom P c) : Prop :=
  ∀ p : F,
    DataLink.Cofinal (fun t => r.event t = .sendForward p) →
    DataLink.Cofinal (fun t => r.event t = .receiveForward p)

/-- Per-packet strong loss limitation on the reverse wire. -/
def BackSLL (P : ConcreteProtocol S R M F B) {c : Config S R F B}
    (r : LabelledRunFrom P c) : Prop :=
  ∀ p : B,
    DataLink.Cofinal (fun t => r.event t = .sendBack p) →
    DataLink.Cofinal (fun t => r.event t = .receiveBack p)

/-- Full fairness contract on a labelled count-channel execution. -/
def LabelledRunFrom.IsFair {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    (r : LabelledRunFrom P c) : Prop :=
  EndpointWeakFair P r ∧ ForwardSLL P r ∧ BackSLL P r

theorem LabelledRunFrom.isFair_retain {P : ConcreteProtocol S R M F B}
    {c : Config S R F B} (r : LabelledRunFrom P c) (reserve : F → Nat) :
    (r.retain reserve).IsFair ↔ r.IsFair := by
  constructor
  · rintro ⟨hwf, hfwd, hback⟩
    refine ⟨?_, hfwd, hback⟩
    intro τ start
    obtain ⟨t, ht, h⟩ := hwf τ start
    exact ⟨t, ht, h.imp (fun hdis hen => hdis ((endpointTaskEnabled_retain P _ _ _).2 hen)) id⟩
  · rintro ⟨hwf, hfwd, hback⟩
    refine ⟨?_, hfwd, hback⟩
    intro τ start
    obtain ⟨t, ht, h⟩ := hwf τ start
    exact ⟨t, ht, h.imp (fun hdis hen => hdis ((endpointTaskEnabled_retain P _ _ _).1 hen)) id⟩

/-- A plain `ReorderingEfficiency.RunFrom` execution is SLL-fair if it admits a
fair labelled lift preserving states and abstract actions. -/
def SLLFair (P : ConcreteProtocol S R M F B) {c : Config S R F B}
    (r : RunFrom P.toProtocol c) : Prop :=
  ∃ lr : LabelledRunFrom P c, lr.toRunFrom = r ∧ lr.IsFair

theorem SLLFair.retain {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    {r : RunFrom P.toProtocol c} (hfair : SLLFair P r) (reserve : F → Nat) :
    SLLFair P (r.retain P.toProtocol reserve) := by
  obtain ⟨lr, rfl, hlr⟩ := hfair
  exact ⟨lr.retain reserve, lr.toRunFrom_retain reserve, (lr.isFair_retain reserve).2 hlr⟩

theorem SLLFair.forwardSLL {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    {r : RunFrom P.toProtocol c} (hfair : SLLFair P r) (p : F)
    (hsent : DataLink.Cofinal (fun t => r.event t = .sendForward p)) :
    DataLink.Cofinal (fun t => r.event t = .receiveForward p) := by
  obtain ⟨lr, rfl, _, hfwd, _⟩ := hfair
  have hsent' : DataLink.Cofinal (fun t => lr.event t = .sendForward p) := by
    intro start
    obtain ⟨t, ht, h⟩ := hsent start
    refine ⟨t, ht, ?_⟩
    cases he : lr.event t <;>
      simp [LabelledRunFrom.toRunFrom, LabelledAction.toAbstract, he] at h
    subst h
    exact he
  intro start
  obtain ⟨t, ht, hrec⟩ := hfwd p hsent' start
  exact ⟨t, ht, by simp [LabelledRunFrom.toRunFrom, LabelledAction.toAbstract, hrec]⟩

theorem SLLFair.backSLL {P : ConcreteProtocol S R M F B} {c : Config S R F B}
    {r : RunFrom P.toProtocol c} (hfair : SLLFair P r) (p : B)
    (hsent : DataLink.Cofinal (fun t => r.event t = .sendBack p)) :
    DataLink.Cofinal (fun t => r.event t = .receiveBack p) := by
  obtain ⟨lr, rfl, _, _, hback⟩ := hfair
  have hsent' : DataLink.Cofinal (fun t => lr.event t = .sendBack p) := by
    intro start
    obtain ⟨t, ht, h⟩ := hsent start
    refine ⟨t, ht, ?_⟩
    cases he : lr.event t <;>
      simp [LabelledRunFrom.toRunFrom, LabelledAction.toAbstract, he] at h
    subst h
    exact he
  intro start
  obtain ⟨t, ht, hrec⟩ := hback p hsent' start
  exact ⟨t, ht, by simp [LabelledRunFrom.toRunFrom, LabelledAction.toAbstract, hrec]⟩

private structure ChosenStep (P : ConcreteProtocol S R M F B) (c : Config S R F B) where
  action : LabelledAction M F B
  next : Config S R F B
  valid : LabelledStep P c action next

open Classical in
private noncomputable def stepChoice (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (slot : Slot F B) : ChosenStep P c :=
  match slot with
  | .endpoint τ =>
      if h : EndpointTaskEnabled P c τ then
        ⟨Classical.choose h,
          Classical.choose (Classical.choose_spec h),
          (Classical.choose_spec (Classical.choose_spec h)).2⟩
      else
        ⟨.idle, c, .idle c⟩
  | .forward p =>
      if hpos : 0 < c.forward p then
        ⟨.receiveForward p,
          { c with
            receiver := Classical.choose (P.forwardEnabled c.receiver p)
            forward := Function.update c.forward p (c.forward p - 1) },
          .receiveForward c p
            (Classical.choose (P.forwardEnabled c.receiver p))
            hpos
            (Classical.choose_spec (P.forwardEnabled c.receiver p))⟩
      else
        ⟨.idle, c, .idle c⟩
  | .back p =>
      if hpos : 0 < c.back p then
        ⟨.receiveBack p,
          { c with
            sender := Classical.choose (P.backEnabled c.sender p)
            back := Function.update c.back p (c.back p - 1) },
          .receiveBack c p
            (Classical.choose (P.backEnabled c.sender p))
            hpos
            (Classical.choose_spec (P.backEnabled c.sender p))⟩
      else
        ⟨.idle, c, .idle c⟩
  | .noop =>
      ⟨.idle, c, .idle c⟩

private theorem stepChoice_endpoint (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (τ : Nat) :
    ¬ EndpointTaskEnabled P c τ ∨
      endpointTaskOf P (stepChoice P c (.endpoint τ)).action = some τ := by
  by_cases h : EndpointTaskEnabled P c τ
  · right
    simp only [stepChoice, dite_eq_left h]
    exact (Classical.choose_spec (Classical.choose_spec h)).1
  · exact Or.inl h

private theorem stepChoice_forward (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (p : F) (hpos : 0 < c.forward p) :
    (stepChoice P c (.forward p)).action = .receiveForward p := by
  simp only [stepChoice, dite_eq_left hpos]

private theorem stepChoice_back (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (p : B) (hpos : 0 < c.back p) :
    (stepChoice P c (.back p)).action = .receiveBack p := by
  simp only [stepChoice, dite_eq_left hpos]

private theorem stepChoice_ne_submit (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (slot : Slot F B) (m : M) :
    (stepChoice P c slot).action ≠ .submit m := by
  cases slot with
  | endpoint τ =>
      by_cases h : EndpointTaskEnabled P c τ
      · simp only [stepChoice, dite_eq_left h]
        intro heq
        have htask := (Classical.choose_spec (Classical.choose_spec h)).1
        rw [heq] at htask
        simp [endpointTaskOf] at htask
      · simp only [stepChoice, dite_eq_right h]
        intro heq
        cases heq
  | forward p =>
      by_cases hpos : 0 < c.forward p
      · simp only [stepChoice, dite_eq_left hpos]; intro heq; cases heq
      · simp only [stepChoice, dite_eq_right hpos]; intro heq; cases heq
  | back p =>
      by_cases hpos : 0 < c.back p
      · simp only [stepChoice, dite_eq_left hpos]; intro heq; cases heq
      · simp only [stepChoice, dite_eq_right hpos]; intro heq; cases heq
  | noop =>
      simp only [stepChoice]; intro heq; cases heq

private theorem stepChoice_submitted (P : ConcreteProtocol S R M F B)
    (c : Config S R F B) (slot : Slot F B) :
    (stepChoice P c slot).next.submitted = c.submitted :=
  (stepChoice P c slot).valid.submitted_eq_of_ne_submit (stepChoice_ne_submit P c slot)

private noncomputable def scheduledState (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (c₀ : Config S R F B) :
    Nat → Config S R F B
  | 0 => c₀
  | t + 1 => (stepChoice P (scheduledState P eF eB c₀ t) (scheduleSlot eF eB t)).next

private noncomputable def scheduledRun (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (c₀ : Config S R F B) :
    LabelledRunFrom P c₀ where
  state := scheduledState P eF eB c₀
  event t := (stepChoice P (scheduledState P eF eB c₀ t) (scheduleSlot eF eB t)).action
  start := rfl
  step t := (stepChoice P (scheduledState P eF eB c₀ t) (scheduleSlot eF eB t)).valid

private theorem scheduledRun_submitted (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (c₀ : Config S R F B) (t : Nat) :
    ((scheduledRun P eF eB c₀).state t).submitted = c₀.submitted := by
  induction t with
  | zero => rfl
  | succ t ih =>
      exact (stepChoice_submitted P (scheduledState P eF eB c₀ t) (scheduleSlot eF eB t)).trans ih

private theorem scheduledRun_endpointWeakFair (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (c₀ : Config S R F B) :
    EndpointWeakFair P (scheduledRun P eF eB c₀) := by
  intro τ start
  obtain ⟨t, ht, hslot⟩ := scheduleSlot_endpoint_cofinal eF eB τ start
  refine ⟨t, ht, ?_⟩
  simpa [scheduledRun, hslot] using stepChoice_endpoint P (scheduledState P eF eB c₀ t) τ

private theorem scheduledRun_forwardSLL (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (heF : ∀ p, ∃ n, eF n = some p)
    (c₀ : Config S R F B) :
    ForwardSLL P (scheduledRun P eF eB c₀) := by
  intro p hsent start
  by_contra hno
  have hnever : ∀ t, start ≤ t → (scheduledRun P eF eB c₀).event t ≠ .receiveForward p := by
    intro t ht hrec
    exact hno ⟨t, ht, hrec⟩
  obtain ⟨t₁, ht₁, hsend⟩ := hsent start
  have hpos₁ : 0 < ((scheduledRun P eF eB c₀).state (t₁ + 1)).forward p :=
    LabelledStep.forward_pos_of_send (hsend ▸ (scheduledRun P eF eB c₀).step t₁)
  have hpos_all : ∀ k, 0 < ((scheduledRun P eF eB c₀).state (t₁ + 1 + k)).forward p := by
    intro k
    induction k with
    | zero => exact hpos₁
    | succ k ih =>
        have hstep := (scheduledRun P eF eB c₀).step (t₁ + 1 + k)
        have hle := hstep.forward_le_of_ne_receive (hnever (t₁ + 1 + k) (by omega))
        exact Nat.lt_of_lt_of_le ih hle
  obtain ⟨t₂, ht₂, hslot⟩ := scheduleSlot_forward_cofinal eF eB heF p (t₁ + 1)
  have hpos₂ : 0 < ((scheduledRun P eF eB c₀).state t₂).forward p := by
    have hk := hpos_all (t₂ - (t₁ + 1))
    have heq : t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ := by omega
    simpa [heq] using hk
  have hrec : (scheduledRun P eF eB c₀).event t₂ = .receiveForward p := by
    change (stepChoice P (scheduledState P eF eB c₀ t₂) (scheduleSlot eF eB t₂)).action =
      .receiveForward p
    rw [hslot]
    exact stepChoice_forward P (scheduledState P eF eB c₀ t₂) p hpos₂
  exact hnever t₂ (by omega) hrec

private theorem scheduledRun_backSLL (P : ConcreteProtocol S R M F B)
    (eF : Nat → Option F) (eB : Nat → Option B) (heB : ∀ p, ∃ n, eB n = some p)
    (c₀ : Config S R F B) :
    BackSLL P (scheduledRun P eF eB c₀) := by
  intro p hsent start
  by_contra hno
  have hnever : ∀ t, start ≤ t → (scheduledRun P eF eB c₀).event t ≠ .receiveBack p := by
    intro t ht hrec
    exact hno ⟨t, ht, hrec⟩
  obtain ⟨t₁, ht₁, hsend⟩ := hsent start
  have hpos₁ : 0 < ((scheduledRun P eF eB c₀).state (t₁ + 1)).back p :=
    LabelledStep.back_pos_of_send (hsend ▸ (scheduledRun P eF eB c₀).step t₁)
  have hpos_all : ∀ k, 0 < ((scheduledRun P eF eB c₀).state (t₁ + 1 + k)).back p := by
    intro k
    induction k with
    | zero => exact hpos₁
    | succ k ih =>
        have hstep := (scheduledRun P eF eB c₀).step (t₁ + 1 + k)
        have hle := hstep.back_le_of_ne_receive (hnever (t₁ + 1 + k) (by omega))
        exact Nat.lt_of_lt_of_le ih hle
  obtain ⟨t₂, ht₂, hslot⟩ := scheduleSlot_back_cofinal eF eB heB p (t₁ + 1)
  have hpos₂ : 0 < ((scheduledRun P eF eB c₀).state t₂).back p := by
    have hk := hpos_all (t₂ - (t₁ + 1))
    have heq : t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ := by omega
    simpa [heq] using hk
  have hrec : (scheduledRun P eF eB c₀).event t₂ = .receiveBack p := by
    change (stepChoice P (scheduledState P eF eB c₀ t₂) (scheduleSlot eF eB t₂)).action =
      .receiveBack p
    rw [hslot]
    exact stepChoice_back P (scheduledState P eF eB c₀ t₂) p hpos₂
  exact hnever t₂ (by omega) hrec

/-- Finite-loss continuation on labelled runs for arbitrary cuts whenever both
wire alphabets are enumerable: abandons pending forward packets, retains pending
return packets, performs no new submissions, and stays SLL-fair after framing
`c.forward` back in as unreceived ghost occurrences. -/
theorem labelled_continueAfterLoss_of_enum (P : ConcreteProtocol S R M F B)
    (heF : ∃ eF : Nat → Option F, ∀ p : F, ∃ n, eF n = some p)
    (heB : ∃ eB : Nat → Option B, ∀ p : B, ∃ n, eB n = some p)
    (c : Config S R F B) :
    ∃ r : LabelledRunFrom P c.withoutForward,
      (r.retain c.forward).IsFair ∧ ∀ t, (r.state t).submitted = c.submitted := by
  obtain ⟨eF, hF⟩ := heF
  obtain ⟨eB, hB⟩ := heB
  refine ⟨scheduledRun P eF eB c.withoutForward, ?_, ?_⟩
  · rw [LabelledRunFrom.isFair_retain]
    exact ⟨scheduledRun_endpointWeakFair P eF eB c.withoutForward,
      scheduledRun_forwardSLL P eF eB hF c.withoutForward,
      scheduledRun_backSLL P eF eB hB c.withoutForward⟩
  · intro t
    exact scheduledRun_submitted P eF eB c.withoutForward t

/-- Plain `RunFrom` finite-loss continuation for arbitrary cuts with enumerable
wire alphabets. -/
theorem continueAfterLoss_of_enum (P : ConcreteProtocol S R M F B)
    (heF : ∃ eF : Nat → Option F, ∀ p : F, ∃ n, eF n = some p)
    (heB : ∃ eB : Nat → Option B, ∀ p : B, ∃ n, eB n = some p)
    (c : Config S R F B) :
    ∃ r : RunFrom P.toProtocol c.withoutForward,
      SLLFair P (r.retain P.toProtocol c.forward) ∧
      ∀ t, (r.state t).submitted = c.submitted := by
  obtain ⟨lr, hfair, hsub⟩ := labelled_continueAfterLoss_of_enum P heF heB c
  exact ⟨lr.toRunFrom, ⟨lr.retain c.forward, lr.toRunFrom_retain c.forward, hfair⟩, hsub⟩

/-- Finite-loss continuation for arbitrary cuts with finite wire alphabets,
derived unconditionally without assuming reachability, safety, or progress. -/
theorem continueAfterLoss [Fintype F] [Fintype B]
    (P : ConcreteProtocol S R M F B) (c : Config S R F B) :
    ∃ r : RunFrom P.toProtocol c.withoutForward,
      SLLFair P (r.retain P.toProtocol c.forward) ∧
      ∀ t, (r.state t).submitted = c.submitted :=
  continueAfterLoss_of_enum P (exists_enum_of_fintype F) (exists_enum_of_fintype B) c

/-- Instantiate `ReorderingEfficiency.FairService` for `SLLFair P`.
Count safety and delivery progress on SLL-fair runs are the only service
hypotheses; `continueAfterLoss` is proved unconditionally from the model. -/
theorem sllFairService [Fintype F] [Fintype B]
    (P : ConcreteProtocol S R M F B)
    (safety : ∀ {c}, Reachable P.toProtocol c → ∀ r : RunFrom P.toProtocol c,
      SLLFair P r → ∀ t, (r.state t).delivered ≤ (r.state t).submitted)
    (progress : ∀ {c}, Reachable P.toProtocol c → ∀ r : RunFrom P.toProtocol c,
      SLLFair P r → ∃ t, c.submitted ≤ (r.state t).delivered) :
    FairService P.toProtocol (SLLFair P) where
  continueAfterLoss c _ := continueAfterLoss P c
  safety := safety
  progress := progress

/-- Lynch Theorem 22.11 (§22.4.3) for concrete protocols over nonduplicating
reordering links with per-packet strong loss limitation and weakly fair
endpoint tasks: no uniform forward-reception budget works for every message
after every reachable complete cut. -/
theorem textbook_no_uniform_recovery_on_sll_runs [Fintype F] [Fintype B] [Nonempty M]
    (P : ConcreteProtocol S R M F B)
    (safety : ∀ {c}, Reachable P.toProtocol c → ∀ r : RunFrom P.toProtocol c,
      SLLFair P r → ∀ t, (r.state t).delivered ≤ (r.state t).submitted)
    (progress : ∀ {c}, Reachable P.toProtocol c → ∀ r : RunFrom P.toProtocol c,
      SLLFair P r → ∃ t, c.submitted ≤ (r.state t).delivered) :
    ¬ ∃ k, ∀ c, Reachable P.toProtocol c → c.complete →
      ∀ m, MessageExtension P.toProtocol c k m :=
  textbook_no_uniform_recovery_on_fair_runs P.toProtocol
    (sllFairService P safety progress)

private theorem Step.label {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {a : Action M F B} (h : Step P.toProtocol c a d) :
    ∃ label : LabelledAction M F B, label.toAbstract = a ∧ LabelledStep P c label d := by
  cases h with
  | submit m s h => exact ⟨.submit m, rfl, .submit _ m s h⟩
  | emit m r h => exact ⟨.emit m, rfl, .emit _ m r h⟩
  | sendForward p s h => exact ⟨.sendForward p, rfl, .sendForward _ p s h⟩
  | receiveForward p r positive h =>
      exact ⟨.receiveForward p, rfl, .receiveForward _ p r positive h⟩
  | sendBack p r h => exact ⟨.sendBack p, rfl, .sendBack _ p r h⟩
  | receiveBack p s positive h =>
      exact ⟨.receiveBack p, rfl, .receiveBack _ p s positive h⟩
  | senderLocal s h =>
      obtain ⟨k, hk⟩ := h
      exact ⟨.senderLocal k, rfl, .senderLocal _ k s hk⟩
  | receiverLocal r h =>
      obtain ⟨k, hk⟩ := h
      exact ⟨.receiverLocal k, rfl, .receiverLocal _ k r hk⟩
  | idle => exact ⟨.idle, rfl, .idle _⟩

private def LabelledRunFrom.prepend {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {a : LabelledAction M F B} (r : LabelledRunFrom P d) (first : LabelledStep P c a d) :
    LabelledRunFrom P c where
  state | 0 => c | n + 1 => r.state n
  event | 0 => a | n + 1 => r.event n
  start := rfl
  step
    | 0 => by
        change LabelledStep P c a (r.state 0)
        rw [r.start]
        exact first
    | n + 1 => r.step n

private theorem cofinal_succ (p : Nat → Prop) :
    DataLink.Cofinal (fun t => p (t + 1)) ↔ DataLink.Cofinal p := by
  constructor
  · intro h k
    obtain ⟨t, ht, hp⟩ := h k
    exact ⟨t + 1, by omega, hp⟩
  · intro h k
    obtain ⟨t, ht, hp⟩ := h (k + 1)
    refine ⟨t - 1, by omega, ?_⟩
    change p (t - 1 + 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]

private theorem LabelledRunFrom.prepend_fair
    {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {a : LabelledAction M F B} {r : LabelledRunFrom P d}
    (fair : r.IsFair) (first : LabelledStep P c a d) :
    (r.prepend first).IsFair := by
  obtain ⟨tasks, forward, back⟩ := fair
  refine ⟨?_, ?_, ?_⟩
  · intro τ
    exact (cofinal_succ _).1 (tasks τ)
  · intro p sends
    exact (cofinal_succ _).1 (forward p ((cofinal_succ _).2 sends))
  · intro p sends
    exact (cofinal_succ _).1 (back p ((cofinal_succ _).2 sends))

/-- A fair labelled suffix remains fair after any legal finite prefix.
The state at each shifted index still agrees with the original suffix. -/
theorem Path.pasteSLL {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {events : List (Action M F B)} (path : Path P.toProtocol c events d)
    (tail : LabelledRunFrom P d) (fair : tail.IsFair) :
    ∃ r : LabelledRunFrom P c, r.IsFair ∧
      (∀ t, r.state (events.length + t) = tail.state t) ∧
      (∀ t, (r.event (events.length + t)).toAbstract = (tail.event t).toAbstract) ∧
      (∀ t (ht : t < events.length), (r.event t).toAbstract = events[t]) := by
  induction path with
  | nil => exact ⟨tail, fair, by simp, by simp, by simp⟩
  | @cons _ _ _ a events step _ ih =>
      obtain ⟨label, hl, labelled⟩ := step.label
      obtain ⟨r, hr, hs, he, hp⟩ := ih tail fair
      refine ⟨r.prepend labelled, LabelledRunFrom.prepend_fair hr labelled, ?_, ?_, ?_⟩
      · intro t
        rw [show (a :: events).length + t = (events.length + t) + 1 by simp; omega]
        exact hs t
      · intro t
        rw [show (a :: events).length + t = (events.length + t) + 1 by simp; omega]
        exact he t
      · intro t ht
        cases t with
        | zero => exact hl
        | succ t => exact hp t (by simpa using ht)

/-- Lynch Theorem 22.11 with correctness required only for fair executions
from the initial state. Finite prefixes paste onto the fair continuation, so
no theorem premise imposes a separate service guarantee on arbitrary cuts. -/
theorem textbook_no_uniform_recovery_from_initial_on_sll_runs
    [Fintype F] [Fintype B] [Nonempty M] (P : ConcreteProtocol S R M F B)
    (safety : ∀ r : RunFrom P.toProtocol (initial P.toProtocol),
      SLLFair P r → ∀ t, (r.state t).delivered ≤ (r.state t).submitted)
    (progress : ∀ r : RunFrom P.toProtocol (initial P.toProtocol),
      SLLFair P r → ∀ n, ∃ t ≥ n, (r.state n).submitted ≤ (r.state t).delivered) :
    ¬ ∃ k, ∀ c, Reachable P.toProtocol c → c.complete →
      ∀ m, MessageExtension P.toProtocol c k m := by
  apply textbook_no_uniform_recovery_on_sll_runs P
  · intro c hc r hr t
    obtain ⟨events, path⟩ := hc
    obtain ⟨tail, rfl, htail⟩ := hr
    obtain ⟨full, hfull, hs, _⟩ := path.pasteSLL tail htail
    have h := safety full.toRunFrom ⟨full, rfl, hfull⟩ (events.length + t)
    change (full.state (events.length + t)).delivered ≤
      (full.state (events.length + t)).submitted at h
    change (tail.state t).delivered ≤ (tail.state t).submitted
    simpa only [hs] using h
  · intro c hc r hr
    obtain ⟨events, path⟩ := hc
    obtain ⟨tail, rfl, htail⟩ := hr
    obtain ⟨full, hfull, hs, _⟩ := path.pasteSLL tail htail
    obtain ⟨t, ht, hh⟩ := progress full.toRunFrom ⟨full, rfl, hfull⟩ (events.length + 0)
    refine ⟨t - events.length, ?_⟩
    have ht' : events.length + (t - events.length) = t := by omega
    change (full.state (events.length + 0)).submitted ≤ (full.state t).delivered at hh
    rw [← ht', hs, hs, tail.start] at hh
    exact hh

end

end DistributedAlgorithms.IOA.ReorderingEfficiency
