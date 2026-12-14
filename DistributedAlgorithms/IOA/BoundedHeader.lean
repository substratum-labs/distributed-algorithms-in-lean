import DistributedAlgorithms.IOA.DataLink
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# Bounded packets with duplication and reordering

The sender and receiver have independent local states. A channel records the
support of past transmissions. Any packet in that support can be delivered:
a scheduler can retain an old copy, duplicate it, and deliver the duplicate
out of order. Unused copies can be dropped. Endpoint transitions may be
nondeterministic and may inspect entire packet values.

The Wang–Zuck argument applies when the forward packet alphabet is finite.
The reverse alphabet and local state spaces need no finiteness assumption.
-/

namespace DistributedAlgorithms.IOA.BoundedHeader

variable {S R M F B : Type} [DecidableEq F] [DecidableEq B]

/-- The local endpoint relations. Neither endpoint can inspect the wire or the
other endpoint's state. -/
structure Protocol (S R M F B : Type*) where
  senderStart : S
  receiverStart : R
  submit : S → M → S → Prop
  emit : R → M → R → Prop
  sendForward : S → F → S → Prop
  receiveForward : R → F → R → Prop
  sendBack : R → B → R → Prop
  receiveBack : S → B → S → Prop
  senderLocal : S → S → Prop
  receiverLocal : R → R → Prop

structure Config (S R F B : Type*) where
  sender : S
  receiver : R
  forward : Finset F
  back : Finset B
  submitted : Nat
  delivered : Nat

def Protocol.initial (P : Protocol S R M F B) : Config S R F B :=
  ⟨P.senderStart, P.receiverStart, ∅, ∅, 0, 0⟩

variable (P : Protocol S R M F B)

inductive Action (M F B : Type*)
  | submit (m : M)
  | emit (m : M)
  | sendForward (p : F)
  | receiveForward (p : F)
  | sendBack (p : B)
  | receiveBack (p : B)
  | senderLocal
  | receiverLocal
  | idle

/-- Finite-prefix semantics for channels with arbitrary duplication and
reordering. Each receive can retain an old packet for later delivery. -/
inductive Step : Config S R F B → Action M F B → Config S R F B → Prop
  | submit (c) (m : M) (s) : P.submit c.sender m s →
      Step c (.submit m) { c with sender := s, submitted := c.submitted + 1 }
  | emit (c) (m : M) (r) : P.emit c.receiver m r →
      Step c (.emit m) { c with receiver := r, delivered := c.delivered + 1 }
  | sendForward (c) (p : F) (s) : P.sendForward c.sender p s →
      Step c (.sendForward p) { c with sender := s, forward := insert p c.forward }
  | receiveForward (c) (p : F) (r) : p ∈ c.forward →
      P.receiveForward c.receiver p r → Step c (.receiveForward p) { c with receiver := r }
  | sendBack (c) (p : B) (r) : P.sendBack c.receiver p r →
      Step c (.sendBack p) { c with receiver := r, back := insert p c.back }
  | receiveBack (c) (p : B) (s) : p ∈ c.back →
      P.receiveBack c.sender p s → Step c (.receiveBack p) { c with sender := s }
  | senderLocal (c) (s) : P.senderLocal c.sender s →
      Step c .senderLocal { c with sender := s }
  | receiverLocal (c) (r) : P.receiverLocal c.receiver r →
      Step c .receiverLocal { c with receiver := r }
  | idle (c) : Step c .idle c

/-- On a concrete unordered wire, retaining a copy implements a delivery
that leaves the wire unchanged. Starting from empty lists, one can append
every physical send and use this operation for each abstract receive. -/
theorem retain_copy {A : Type} {packets : List A} {p : A} (available : p ∈ packets) :
    DataLink.Take p packets packets := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem available
  exact .retain before after

/-- A physical send appends a distinct list occurrence. A physical receive
can choose any such occurrence. Other endpoint actions leave the wire alone. -/
inductive WireMove {A : Type} {E : Type*} (send receive : A → E) : E → List A → List A → Prop
  | sendPacket (p : A) (wire) : WireMove send receive (send p) wire (wire ++ [p])
  | receivePacket (p : A) {wire wire'} : DataLink.Take p wire wire' →
      WireMove send receive (receive p) wire wire'
  | unchanged (event : E) (wire) :
      (∀ p, event ≠ send p) → (∀ p, event ≠ receive p) →
      WireMove send receive event wire wire

private theorem retain_on_wire {A : Type} {E : Type*} [DecidableEq A]
    {send receive : A → E} {wire : List A} {p : A} (available : p ∈ wire.toFinset) :
    WireMove send receive (receive p) wire wire :=
  .receivePacket p (retain_copy (List.mem_toFinset.mp available))

/-- Realize either wire of a finite prefix by keeping one list position per
prior send and receiving without deleting that position. The witnesses
compose step by step from two empty lists, with no bound on copy lifetime. -/
theorem Step.realize_wires {c d : Config S R F B} {a} (h : Step P c a d)
    {forward : List F} {back : List B}
    (hf : forward.toFinset = c.forward) (hb : back.toFinset = c.back) :
    ∃ forward' back', forward'.toFinset = d.forward ∧ back'.toFinset = d.back ∧
      WireMove Action.sendForward Action.receiveForward a forward forward' ∧
      WireMove Action.sendBack Action.receiveBack a back back' := by
  cases h with
  | sendForward p s step =>
    exact ⟨forward ++ [p], back, by ext x; simp [hf], hb,
      .sendPacket p forward, .unchanged _ _ (by simp) (by simp)⟩
  | receiveForward p r allowed step =>
    exact ⟨forward, back, hf, hb, retain_on_wire (hf.symm ▸ allowed),
      .unchanged _ _ (by simp) (by simp)⟩
  | sendBack p r step =>
    exact ⟨forward, back ++ [p], hf, by ext x; simp [hb],
      .unchanged _ _ (by simp) (by simp), .sendPacket p back⟩
  | receiveBack p s allowed step =>
    exact ⟨forward, back, hf, hb, .unchanged _ _ (by simp) (by simp),
      retain_on_wire (hb.symm ▸ allowed)⟩
  | submit | emit | senderLocal | receiverLocal | idle =>
    exact ⟨forward, back, hf, hb, .unchanged _ _ (by simp) (by simp),
      .unchanged _ _ (by simp) (by simp)⟩

/-- Finite executions, extended at the right. -/
inductive Steps (c : Config S R F B) : Config S R F B → Prop
  | nil : Steps c c
  | snoc {d e a} : Steps c d → Step P d a e → Steps c e

def Reachable (c : Config S R F B) : Prop := Steps P P.initial c

theorem Steps.trans {c d e : Config S R F B} (first : Steps P c d)
    (second : Steps P d e) : Steps P c e := by
  induction second with
  | nil => exact first
  | snoc _ last ih => exact .snoc ih last

theorem Step.forward_subset {c d : Config S R F B} {a} (h : Step P c a d) :
    c.forward ⊆ d.forward := by
  cases h
  all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.rfl

theorem Steps.forward_subset {c d : Config S R F B} (h : Steps P c d) :
    c.forward ⊆ d.forward := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | snoc _ last ih => exact ih.trans (last.forward_subset P)

/-- Some reachable prefix has sent every forward packet that can appear
along any of its continuations. This uses finiteness only at the wire. -/
theorem exists_saturated_prefix [Fintype F] :
    ∃ c, Reachable P c ∧ ∀ d, Steps P c d → d.forward = c.forward := by
  let possible (n : Nat) := ∃ c, Reachable P c ∧ c.forward.card = n
  classical
  have atZero : possible 0 := ⟨P.initial, .nil, rfl⟩
  obtain ⟨c, hc, hcard⟩ :=
    Nat.findGreatest_spec (P := possible) (Nat.zero_le (Fintype.card F)) atZero
  refine ⟨c, hc, fun d hcd => ?_⟩
  apply (Finset.eq_of_subset_of_card_le (hcd.forward_subset P) ?_).symm
  rw [hcard]
  exact Nat.le_findGreatest (P := possible) (Finset.card_le_univ _)
    ⟨d, hc.trans P hcd, rfl⟩

/-- Keep the sender frozen and replay exactly the receiver's actions. A forward
delivery can use a duplicate because its packet type was already present.
Reverse sends still occur, without requiring any sender step to consume them. -/
theorem replay_receiver {c d : Config S R F B} (run : Steps P c d)
    (saturated : ∀ e, Steps P c e → e.forward = c.forward) :
    ∃ replay, Steps P c replay ∧ replay.sender = c.sender ∧
      replay.submitted = c.submitted ∧ replay.receiver = d.receiver ∧
      replay.delivered = d.delivered ∧ replay.forward = c.forward := by
  induction run with
  | nil => exact ⟨c, .nil, rfl, rfl, rfl, rfl, rfl⟩
  | @snoc d e a prior last ih =>
    obtain ⟨q, hq, hsender, hsubmitted, hreceiver, hdelivered, hforward⟩ := ih
    cases last with
    | submit | sendForward | receiveBack | senderLocal | idle =>
      exact ⟨q, hq, hsender, hsubmitted, hreceiver, hdelivered, hforward⟩
    | emit m r step =>
      exact ⟨_, .snoc hq (.emit q m r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, congrArg (· + 1) hdelivered, hforward⟩
    | receiveForward p r available step =>
      have inQ : p ∈ q.forward := by simpa [hforward, saturated d prior] using available
      exact ⟨_, .snoc hq (.receiveForward q p r inQ (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩
    | sendBack p r step =>
      exact ⟨_, .snoc hq (.sendBack q p r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩
    | receiverLocal r step =>
      exact ⟨_, .snoc hq (.receiverLocal q r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩

/-- The prefix consequence of delivery liveness. Supply one additional input and
eventually see enough outputs to account for every submission, including it. -/
def SingleSubmissionProgress : Prop :=
  ∀ c, Reachable P c → ∃ d, Steps P c d ∧
    d.submitted = c.submitted + 1 ∧ d.submitted ≤ d.delivered

/-- A weak safety requirement, implied by occurrence-sensitive reliable FIFO. -/
def CountSafety : Prop := ∀ c, Reachable P c → c.delivered ≤ c.submitted

/-- The receiver can be made to produce too many outputs with no new submission.
Neither FIFO order nor correctness of the individual output values is used. -/
theorem duplicating_reordering_excess [Fintype F]
    (progress : SingleSubmissionProgress P) :
    ∃ c d, Reachable P c ∧ Steps P c d ∧ d.submitted = c.submitted ∧
      c.submitted < d.delivered := by
  obtain ⟨c, hc, saturated⟩ := exists_saturated_prefix P
  obtain ⟨d, hd, submits, delivers⟩ := progress c hc
  obtain ⟨r, hr, _, noNew, _, sameOutputs, _⟩ := replay_receiver P hd saturated
  exact ⟨c, r, hc, hr, noNew, by omega⟩

theorem duplicating_reordering_impossible [Fintype F]
    (progress : SingleSubmissionProgress P) : ¬ CountSafety P := by
  intro safe
  obtain ⟨c, d, hc, hd, noNew, excess⟩ := duplicating_reordering_excess P progress
  have bound := safe d (hc.trans P hd)
  omega

/-- An infinite legal continuation with a specified starting cut. Its counters
include the finite prefix already executed. -/
structure RunFrom (c : Config S R F B) where
  state : Nat → Config S R F B
  start : state 0 = c
  action : Nat → Action M F B
  step : ∀ t, Step P (state t) (action t) (state (t + 1))

theorem RunFrom.steps {c : Config S R F B} (r : RunFrom P c) (t : Nat) :
    Steps P c (r.state t) := by
  induction t with
  | zero => rw [r.start]; exact .nil
  | succ t ih => exact .snoc ih (r.step t)

theorem Step.submitted_mono {c d : Config S R F B} {a} (h : Step P c a d) :
    c.submitted ≤ d.submitted := by
  cases h
  all_goals first | exact Nat.le_succ _ | exact Nat.le_refl _

theorem RunFrom.submitted_mono {c : Config S R F B} (r : RunFrom P c) :
    Monotone (fun t => (r.state t).submitted) :=
  monotone_nat_of_le_succ fun t => (r.step t).submitted_mono P

/-- The textbook live-run argument. The fairness predicate can describe endpoint
tasks and the two physical channels. The environment must admit a fair
continuation with zero or one more submission from every legal finite prefix.
The service properties are only assumed on fair runs. -/
theorem duplicating_reordering_impossible_on_fair_runs [Fintype F]
    (Fair : ∀ {c}, RunFrom P c → Prop)
    (continueLive : ∀ c, Reachable P c → ∀ added : Fin 2,
      ∃ r : RunFrom P c, Fair r ∧
        (∀ t, (r.state t).submitted ≤ c.submitted + added.val) ∧
        ∃ t, (r.state t).submitted = c.submitted + added.val)
    (liveDelivery : ∀ c, Reachable P c → ∀ r : RunFrom P c, Fair r →
      ∀ t, ∃ u ≥ t, (r.state t).submitted ≤ (r.state u).delivered)
    (liveSafety : ∀ c, Reachable P c → ∀ r : RunFrom P c, Fair r →
      ∀ t, (r.state t).delivered ≤ (r.state t).submitted) : False := by
  have progress : SingleSubmissionProgress P := by
    intro c hc
    obtain ⟨r, fair, limit, t, submitted⟩ := continueLive c hc 1
    obtain ⟨u, later, delivered⟩ := liveDelivery c hc r fair t
    have increasing : (r.state t).submitted ≤ (r.state u).submitted :=
      r.submitted_mono P later
    have bounded := limit u
    change (r.state t).submitted = c.submitted + 1 at submitted
    change (r.state u).submitted ≤ c.submitted + 1 at bounded
    exact ⟨r.state u, r.steps P u, by omega, by omega⟩
  apply duplicating_reordering_impossible P progress
  intro c hc
  obtain ⟨r, fair, _, _⟩ := continueLive c hc 0
  simpa only [r.start] using liveSafety c hc r fair 0

end DistributedAlgorithms.IOA.BoundedHeader
