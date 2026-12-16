import DistributedAlgorithms.RegisteredTree

namespace DistributedAlgorithms.TreeConvergecast

open Synchronous

/-!
# One-Shot Synchronous Tree Convergecast

Starting at a fresh boundary after the BFS snapshot at horizon `D` and its one-round
reverse registration (`TreeBroadcast.registration`), each vertex uses only its local
BFS `marked` bit, its actual BFS `parent`, its cached `TreeBroadcast.childPort` set,
and its own tagged `Fin n` identifier.

Every marked vertex latches incoming reports from its registered children (preserving
staggered arrivals), becomes persistently ready with the union of its own identifier
and all child payloads once every registered child has reported, and sends that
aggregate once to its parent (the root reports locally; unmarked vertices remain
inactive and silent).
-/

/-- Finite set of tagged node contributors represented as a characteristic map. -/
abbrev Contributors (n : Nat) := Fin n → Bool

/-- Reachability from the root in the underlying directed graph. -/
def Reachable {n : Nat} (e : Fin n → Fin n → Bool) (r v : Fin n) : Prop :=
  ∃ k, Walk e (fun x => x == r) k v

/-- Local setup supplied to each vertex from the actual BFS and registration snapshots. -/
structure Setup (n : Nat) where
  marked : Bool
  parent : Option (Fin n)
  children : Fin n → Bool

/-- Local convergecast state at a vertex. -/
structure State (n : Nat) where
  marked : Bool
  parent : Option (Fin n)
  children : Fin n → Bool
  received : Fin n → Option (Contributors n)
  result : Option (Contributors n)
  sent : Bool

/-- Whether every registered child port has delivered a report. -/
def allChildrenReceived {n : Nat} (children : Fin n → Bool)
    (received : Fin n → Option (Contributors n)) : Bool :=
  (List.finRange n).all (fun c => !children c || (received c).isSome)

/-- Combine a node's own tagged identifier with all latched registered-child payloads. -/
def buildAggregate {n : Nat} (v : Fin n) (children : Fin n → Bool)
    (received : Fin n → Option (Contributors n)) : Contributors n :=
  fun x => (x == v) || (List.finRange n).any (fun c =>
    children c && match received c with
      | some agg => agg x
      | none => false)

/-- Latch newly delivered reports from registered children without overwriting prior ones. -/
def latchReceived {n : Nat} (s : State n) (inbox : Fin n → Option (Contributors n)) (c : Fin n) :
    Option (Contributors n) :=
  match s.received c with
  | some agg => some agg
  | none => if s.children c then inbox c else none

/-- Freeze any existing observable result; otherwise construct it once all children reported. -/
def nextResult {n : Nat} (v : Fin n) (s : State n)
    (received' : Fin n → Option (Contributors n)) : Option (Contributors n) :=
  match s.result with
  | some agg => some agg
  | none =>
    if s.marked && allChildrenReceived s.children received' then
      some (buildAggregate v s.children received')
    else
      none

/-- Mark the unique upward report as spent once a ready node with a parent executes a round. -/
def nextSent {n : Nat} (s : State n) : Bool :=
  s.sent || (s.result.isSome && s.parent.isSome)

/-- Explicit observable readiness predicate on a local state. -/
def isReady {n : Nat} (s : State n) : Bool :=
  s.result.isSome

/-- One-shot synchronous convergecast protocol over pre-registered parent/child ports.
Notice `D` does not appear anywhere in the protocol. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (Setup n) (State n) (Contributors n) where
  edge := edge
  init := fun v setup =>
    { marked := setup.marked
      parent := setup.parent
      children := setup.children
      received := fun _ => none
      result :=
        if setup.marked && allChildrenReceived setup.children (fun _ => none) then
          some (buildAggregate v setup.children (fun _ => none))
        else
          none
      sent := false }
  send := fun _ s dst =>
    if !s.sent && (s.parent == some dst) then s.result else none
  update := fun v s inbox =>
    let rec' := latchReceived s inbox
    { marked := s.marked
      parent := s.parent
      children := s.children
      received := rec'
      result := nextResult v s rec'
      sent := nextSent s }

/-- Actual local setup taken from the BFS snapshot at horizon `D` and its one-round registration. -/
def setupInput {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) (v : Fin n) : Setup n :=
  { marked := (run (BFS.protocol e r) (fun _ => ()) D v).marked
    parent := TreeBroadcast.registrationInput e r D v
    children := TreeBroadcast.childPort e r D v }

/-- Convergecast configuration at boundary `t`. -/
abbrev config {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) (t : Nat) :
    Fin n → State n :=
  run (protocol e) (setupInput e r D) t

/-! ## Registered BFS Tree Geometry -/

theorem atDistance_unique {n : Nat} {e : Fin n → Fin n → Bool} {r v : Fin n} {d₁ d₂ : Nat}
    (h₁ : BFS.AtDistance e r v d₁) (h₂ : BFS.AtDistance e r v d₂) : d₁ = d₂ := by
  by_cases hlt : d₁ < d₂
  · exact False.elim (h₂.2 d₁ hlt h₁.1)
  · by_cases hgt : d₂ < d₁
    · exact False.elim (h₁.2 d₂ hgt h₂.1)
    · omega

theorem atDistance_zero_iff {n : Nat} (e : Fin n → Fin n → Bool) (r v : Fin n) :
    BFS.AtDistance e r v 0 ↔ v = r := by
  constructor
  · intro h
    cases h.1 with
    | seed _ hs => simpa using hs
  · rintro rfl
    exact ⟨Walk.seed v (by simp), fun k hk => by omega⟩

theorem childPort_iff_parent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (u v : Fin n) :
    TreeBroadcast.childPort e r D u v = true ↔
      (run (BFS.protocol e r) (fun _ => ()) D v).parent = some u :=
  TreeBroadcast.registration_iff_parent e r D symm v u

theorem childPort_marked_child {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) {u v : Fin n}
    (h : TreeBroadcast.childPort e r D u v = true) :
    (run (BFS.protocol e r) (fun _ => ()) D v).marked = true := by
  have hp := (childPort_iff_parent e r D symm u v).mp h
  exact TreeBroadcast.parent_some_marked e r v D (by simp [hp])

/-- A cached parent-to-child port always increases shortest BFS depth by exactly one. -/
theorem childPort_depth {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) {u v : Fin n}
    (h : TreeBroadcast.childPort e r D u v = true) :
    ∃ d, d + 1 ≤ D ∧ BFS.AtDistance e r u d ∧ BFS.AtDistance e r v (d + 1) := by
  have hp : (run (BFS.protocol e r) (fun _ => ()) D v).parent = some u :=
    (childPort_iff_parent e r D symm u v).mp h
  have hv_marked : (run (BFS.protocol e r) (fun _ => ()) D v).marked = true :=
    TreeBroadcast.parent_some_marked e r v D (by simp [hp])
  obtain ⟨dv, hdv_le, hdv, _⟩ := BFS.marked_parent_chain e r v D hv_marked
  cases dv with
  | zero =>
    have hvr : v = r := (atDistance_zero_iff e r v).mp hdv
    subst v
    have hrp := BFS.root_parent e r D
    rw [hrp] at hp
    contradiction
  | succ d =>
    obtain ⟨p, hp_disc, _, _, hp_dist⟩ := BFS.parent_at_discovery e r v d hdv
    have hv_disc : (run (BFS.protocol e r) (fun _ => ()) (d + 1) v).marked = true :=
      (BFS.marked_iff_walk e r (d + 1) v).mpr hdv.1
    have hstab := BFS.parent_stable e r v hdv_le hv_disc
    rw [hp, hp_disc] at hstab
    injection hstab with hup
    subst hup
    exact ⟨d, hdv_le, hp_dist, hdv⟩

theorem no_child_at_max_depth {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (u : Fin n) (hdist : BFS.AtDistance e r u D) :
    ∀ v : Fin n, TreeBroadcast.childPort e r D u v = false := by
  intro v
  cases hc : TreeBroadcast.childPort e r D u v with
  | false => rfl
  | true =>
    obtain ⟨d, hd_le, hdu, _⟩ := childPort_depth e r D symm hc
    have hdeq : d = D := atDistance_unique hdu hdist
    omega

/-- Rooted subtree relation induced by the cached parent-to-child ports. -/
inductive InSubtree {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) :
    Fin n → Fin n → Prop where
  | refl (v : Fin n) : InSubtree e r D v v
  | step {u c x : Fin n} :
      TreeBroadcast.childPort e r D u c = true →
      InSubtree e r D c x →
      InSubtree e r D u x

theorem InSubtree.of_child {n : Nat} {e : Fin n → Fin n → Bool} {r : Fin n} {D : Nat}
    {u c : Fin n} (hc : TreeBroadcast.childPort e r D u c = true) :
    InSubtree e r D u c :=
  InSubtree.step hc (InSubtree.refl c)

theorem InSubtree.trans {n : Nat} {e : Fin n → Fin n → Bool} {r : Fin n} {D : Nat}
    {u v w : Fin n} (h₁ : InSubtree e r D u v) (h₂ : InSubtree e r D v w) :
    InSubtree e r D u w := by
  induction h₁ with
  | refl _ => exact h₂
  | step hc _ ih => exact InSubtree.step hc (ih h₂)

theorem inSubtree_marked {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) {u x : Fin n}
    (hsub : InSubtree e r D u x)
    (hu : (run (BFS.protocol e r) (fun _ => ()) D u).marked = true) :
    (run (BFS.protocol e r) (fun _ => ()) D x).marked = true := by
  induction hsub with
  | refl _ => exact hu
  | step hc _ ih => exact ih (childPort_marked_child e r D symm hc)

theorem inSubtree_root_iff_marked {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (x : Fin n) :
    InSubtree e r D r x ↔ (run (BFS.protocol e r) (fun _ => ()) D x).marked = true := by
  constructor
  · intro hsub
    have hr : (run (BFS.protocol e r) (fun _ => ()) D r).marked = true :=
      (BFS.marked_iff_walk e r D r).mpr
        (TreeBroadcast.walk_later (Walk.seed r (by simp)) (Nat.zero_le D))
    exact inSubtree_marked e r D symm hsub hr
  · intro hmarked
    obtain ⟨d, hle, hdist, chain⟩ := BFS.marked_parent_chain e r x D hmarked
    clear hmarked hle hdist
    induction chain with
    | root => exact InSubtree.refl r
    | child ptr _ _ ih =>
      have hc := (childPort_iff_parent e r D symm _ _).mpr ptr
      exact InSubtree.trans ih (InSubtree.of_child hc)

theorem inSubtree_root_iff_reachable {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) (x : Fin n) :
    InSubtree e r D r x ↔ Reachable e r x := by
  rw [inSubtree_root_iff_marked e r D symm x, BFS.marked_iff_walk]
  exact ⟨fun w => ⟨D, w⟩, fun h => cover x h⟩

/-! ## Local Helper Equivalences & Structural Invariants -/

theorem allChildrenReceived_iff {n : Nat} (children : Fin n → Bool)
    (received : Fin n → Option (Contributors n)) :
    allChildrenReceived children received = true ↔
      ∀ c : Fin n, children c = true → (received c).isSome = true := by
  simp only [allChildrenReceived, List.all_eq_true]
  constructor
  · intro h c hc
    have h1 := h c (List.mem_finRange c)
    simp [hc] at h1
    exact h1
  · intro h c _
    cases hc : children c
    · simp
    · simp [h c hc]

theorem buildAggregate_iff {n : Nat} (v : Fin n) (children : Fin n → Bool)
    (received : Fin n → Option (Contributors n)) (x : Fin n) :
    buildAggregate v children received x = true ↔
      x = v ∨ ∃ c : Fin n, children c = true ∧
        ∃ agg, received c = some agg ∧ agg x = true := by
  unfold buildAggregate
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro (hx | ⟨c, hc, hrec⟩)
    · exact Or.inl (by simpa using hx)
    · cases hrc : received c with
      | none => simp [hrc] at hrec
      | some agg =>
        simp [hrc] at hrec
        exact Or.inr ⟨c, hc, agg, hrc, hrec⟩
  · rintro (rfl | ⟨c, hc, agg, hrc, hax⟩)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨c, hc, by simp [hrc, hax]⟩

theorem buildAggregate_congr {n : Nat} (v : Fin n) (children : Fin n → Bool)
    (rec₁ rec₂ : Fin n → Option (Contributors n))
    (h : ∀ c, children c = true → rec₁ c = rec₂ c) :
    buildAggregate v children rec₁ = buildAggregate v children rec₂ := by
  funext x
  unfold buildAggregate
  apply congrArg ((x == v) || ·)
  apply congrArg (List.any (List.finRange n))
  funext c
  cases hc : children c
  · rfl
  · simp [h c hc]

private theorem run_succ_parent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) :
    (run (protocol e) input (t + 1) v).parent = (run (protocol e) input t v).parent := rfl

private theorem run_succ_received {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) :
    (run (protocol e) input (t + 1) v).received =
      latchReceived (run (protocol e) input t v)
        (fun c => delivery (protocol e) (run (protocol e) input t) c v) := rfl

private theorem run_succ_result {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) :
    (run (protocol e) input (t + 1) v).result =
      nextResult v (run (protocol e) input t v)
        (latchReceived (run (protocol e) input t v)
          (fun c => delivery (protocol e) (run (protocol e) input t) c v)) := rfl

private theorem run_succ_sent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) :
    (run (protocol e) input (t + 1) v).sent = nextSent (run (protocol e) input t v) := rfl

theorem marked_const {n : Nat} (e : Fin n → Fin n → Bool) (input : Fin n → Setup n)
    (t : Nat) (v : Fin n) :
    (run (protocol e) input t v).marked = (input v).marked := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem parent_const {n : Nat} (e : Fin n → Fin n → Bool) (input : Fin n → Setup n)
    (t : Nat) (v : Fin n) :
    (run (protocol e) input t v).parent = (input v).parent := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem children_const {n : Nat} (e : Fin n → Fin n → Bool) (input : Fin n → Setup n)
    (t : Nat) (v : Fin n) :
    (run (protocol e) input t v).children = (input v).children := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-! ## Persistence of Latched Payloads, Readiness, and Sent Flag -/

theorem received_persistent_step {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v c : Fin n) (agg : Contributors n)
    (h : (run (protocol e) input t v).received c = some agg) :
    (run (protocol e) input (t + 1) v).received c = some agg := by
  rw [run_succ_received]
  simp [latchReceived, h]

theorem result_persistent_step {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) (agg : Contributors n)
    (h : (run (protocol e) input t v).result = some agg) :
    (run (protocol e) input (t + 1) v).result = some agg := by
  rw [run_succ_result]
  simp [nextResult, h]

theorem result_persistent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (v : Fin n) (agg : Contributors n) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : (run (protocol e) input t₁ v).result = some agg) :
    (run (protocol e) input t₂ v).result = some agg := by
  induction hle with
  | refl => exact h
  | step _ ih => exact result_persistent_step e input _ v agg ih

theorem ready_persistent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (v : Fin n) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : isReady (run (protocol e) input t₁ v) = true) :
    isReady (run (protocol e) input t₂ v) = true := by
  cases hr : (run (protocol e) input t₁ v).result with
  | none => simp [isReady, hr] at h
  | some agg =>
    simp [isReady, result_persistent e input v agg hle hr]

theorem sent_persistent_step {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n)
    (h : (run (protocol e) input t v).sent = true) :
    (run (protocol e) input (t + 1) v).sent = true := by
  rw [run_succ_sent]
  simp [nextSent, h]

theorem sent_persistent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (v : Fin n) {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : (run (protocol e) input t₁ v).sent = true) :
    (run (protocol e) input t₂ v).sent = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact sent_persistent_step e input _ v ih

theorem ready_implies_marked {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n) (agg : Contributors n)
    (h : (run (protocol e) input t v).result = some agg) :
    (input v).marked = true := by
  induction t generalizing agg with
  | zero =>
    dsimp only [run, protocol] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1
    · simp at h
  | succ t ih =>
    rw [run_succ_result] at h
    dsimp only [nextResult] at h
    cases hprev : (run (protocol e) input t v).result with
    | some agg₀ => exact ih agg₀ hprev
    | none =>
      rw [hprev] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hm := hcond.1
        rwa [marked_const] at hm
      · simp at h

theorem unmarked_never_ready {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (v : Fin n) (hunmarked : (run (BFS.protocol e r) (fun _ => ()) D v).marked = false) :
    (config e r D t v).result = none := by
  cases hres : (config e r D t v).result with
  | none => rfl
  | some agg =>
    have hm := ready_implies_marked e (setupInput e r D) t v agg hres
    dsimp only [setupInput] at hm
    rw [hunmarked] at hm
    contradiction

theorem sent_implies_ready_and_parent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (v : Fin n)
    (h : (run (protocol e) input t v).sent = true) :
    (run (protocol e) input t v).result.isSome = true ∧ (input v).parent.isSome = true := by
  induction t with
  | zero =>
    simp [run, protocol] at h
  | succ t ih =>
    rw [run_succ_sent] at h
    dsimp only [nextSent] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hsent | ⟨hres, hpar⟩
    · obtain ⟨hres_t, hpar_t⟩ := ih hsent
      refine ⟨?_, hpar_t⟩
      cases hr : (run (protocol e) input t v).result with
      | none => simp [hr] at hres_t
      | some agg =>
        rw [result_persistent_step e input t v agg hr]
        rfl
    · refine ⟨?_, ?_⟩
      · cases hr : (run (protocol e) input t v).result with
        | none => simp [hr] at hres
        | some agg =>
          rw [result_persistent_step e input t v agg hr]
          rfl
      · rwa [parent_const] at hpar

theorem delivery_some_inv {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (c u : Fin n) (agg : Contributors n)
    (h : delivery (protocol e) (run (protocol e) input t) c u = some agg) :
    e c u = true ∧
    (run (protocol e) input t c).sent = false ∧
    (input c).parent = some u ∧
    (run (protocol e) input t c).result = some agg := by
  change (if e c u then
    if !(run (protocol e) input t c).sent && ((run (protocol e) input t c).parent == some u)
    then (run (protocol e) input t c).result else none else none) = some agg at h
  by_cases he : e c u = true
  · by_cases hs : (run (protocol e) input t c).sent = false
    · by_cases hp : (run (protocol e) input t c).parent = some u
      · exact ⟨he, hs, (parent_const e input t c).symm.trans hp, by simpa [he, hs, hp] using h⟩
      · simp [he, hs, hp] at h
    · have htrue : (run (protocol e) input t c).sent = true := by
        cases hb : (run (protocol e) input t c).sent <;> simp_all
      simp [he, htrue] at h
  · have hf := Bool.eq_false_iff.mpr he
    simp [hf] at h

theorem unmarked_no_delivery {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (u v : Fin n) (hunmarked : (run (BFS.protocol e r) (fun _ => ()) D u).marked = false) :
    delivery (protocol e) (config e r D t) u v = none := by
  cases hd : delivery (protocol e) (config e r D t) u v with
  | none => rfl
  | some agg =>
    have ⟨_, _, _, hres⟩ := delivery_some_inv e (setupInput e r D) t u v agg hd
    rw [unmarked_never_ready e r D t u hunmarked] at hres
    contradiction

theorem root_no_delivery {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (v : Fin n) :
    delivery (protocol e) (config e r D t) r v = none := by
  cases hd : delivery (protocol e) (config e r D t) r v with
  | none => rfl
  | some agg =>
    have ⟨_, _, hpar, _⟩ := delivery_some_inv e (setupInput e r D) t r v agg hd
    dsimp only [setupInput] at hpar
    rw [TreeBroadcast.root_parent_none e r D] at hpar
    contradiction

/-- Any latched report agrees with the child's frozen observable result, and witnesses
that the child has already spent its unique send. -/
theorem received_implies_child_sent {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (u c : Fin n) (agg : Contributors n)
    (h : (run (protocol e) input t u).received c = some agg) :
    (input u).children c = true ∧
    (input c).parent = some u ∧
    (run (protocol e) input t c).sent = true ∧
    (run (protocol e) input t c).result = some agg := by
  induction t with
  | zero =>
    simp [run, protocol] at h
  | succ t ih =>
    rw [run_succ_received] at h
    dsimp only [latchReceived] at h
    cases hprev : (run (protocol e) input t u).received c with
    | some agg₀ =>
      rw [hprev] at h
      dsimp only at h
      injection h with heq
      subst heq
      obtain ⟨hch, hpar, hsent, hres⟩ := ih hprev
      exact ⟨hch, hpar, sent_persistent_step e input t c hsent,
        result_persistent_step e input t c agg₀ hres⟩
    | none =>
      rw [hprev] at h
      dsimp only at h
      split at h
      · rename_i hch
        have hch' : (input u).children c = true := by rwa [children_const] at hch
        obtain ⟨_, _, hpar, hres⟩ := delivery_some_inv e input t c u agg h
        have hsent' : (run (protocol e) input (t + 1) c).sent = true := by
          rw [run_succ_sent]
          dsimp only [nextSent]
          have hp_t : (run (protocol e) input t c).parent = some u := by
            rw [parent_const]; exact hpar
          simp [hres, hp_t]
        exact ⟨hch', hpar, hsent', result_persistent_step e input t c agg hres⟩
      · simp at h

theorem received_succ_implies_child_ready {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (u c : Fin n) (agg : Contributors n)
    (h : (run (protocol e) input (t + 1) u).received c = some agg) :
    (input u).children c = true ∧ (run (protocol e) input t c).result = some agg := by
  rw [run_succ_received] at h
  dsimp only [latchReceived] at h
  cases hprev : (run (protocol e) input t u).received c with
  | some agg₀ =>
    rw [hprev] at h
    dsimp only at h
    injection h with heq
    subst heq
    obtain ⟨hch, _, _, hres⟩ := received_implies_child_sent e input t u c agg₀ hprev
    exact ⟨hch, hres⟩
  | none =>
    rw [hprev] at h
    dsimp only at h
    split at h
    · rename_i hch
      have hch' : (input u).children c = true := by rwa [children_const] at hch
      obtain ⟨_, _, _, hres⟩ := delivery_some_inv e input t c u agg h
      exact ⟨hch', hres⟩
    · simp at h

/-- Converse: once a registered child has spent its send, its parent has latched its result. -/
theorem sent_implies_parent_received {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) (u c : Fin n)
    (hc : TreeBroadcast.childPort e r D u c = true)
    (hsent : (config e r D t c).sent = true) :
    (config e r D t u).received c = (config e r D t c).result := by
  induction t with
  | zero =>
    simp [config, run, protocol] at hsent
  | succ t ih =>
    rw [run_succ_sent] at hsent
    dsimp only [nextSent] at hsent
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hsent
    rcases hsent with hprev_sent | ⟨hres_some, _⟩
    · have heq := ih hprev_sent
      obtain ⟨hres_t, _⟩ := sent_implies_ready_and_parent e (setupInput e r D) t c hprev_sent
      cases hr : (config e r D t c).result with
      | none => simp [hr] at hres_t
      | some agg =>
        rw [hr] at heq
        rw [received_persistent_step e (setupInput e r D) t u c agg heq,
            result_persistent_step e (setupInput e r D) t c agg hr]
    · cases hprev_sent : (config e r D t c).sent with
      | true =>
        have heq := ih hprev_sent
        cases hr : (config e r D t c).result with
        | none => simp [hr] at hres_some
        | some agg =>
          rw [hr] at heq
          rw [received_persistent_step e (setupInput e r D) t u c agg heq,
              result_persistent_step e (setupInput e r D) t c agg hr]
      | false =>
        cases hr : (config e r D t c).result with
        | none => simp [hr] at hres_some
        | some agg =>
          have hrec_none : (config e r D t u).received c = none := by
            cases hru : (config e r D t u).received c with
            | none => rfl
            | some agg₀ =>
              have ⟨_, _, hcs, _⟩ :=
                received_implies_child_sent e (setupInput e r D) t u c agg₀ hru
              rw [hprev_sent] at hcs
              contradiction
          have heuc : e u c = true := TreeBroadcast.cached_edge e r D symm hc
          have hecu : e c u = true := by rw [symm]; exact heuc
          have hpar : (config e r D t c).parent = some u := by
            rw [parent_const]
            exact (childPort_iff_parent e r D symm u c).mp hc
          have hch : (config e r D t u).children c = true := by
            rw [children_const]
            exact hc
          have hdel : delivery (protocol e) (config e r D t) c u = some agg := by
            unfold delivery
            dsimp only [protocol]
            simp [hecu, hprev_sent, hpar, hr]
          rw [run_succ_received, result_persistent_step e (setupInput e r D) t c agg hr]
          dsimp only [latchReceived]
          rw [hrec_none]
          dsimp only
          simp [hch, hdel]

/-! ## Safety: No Premature Report and Exact Subtree Coverage -/

theorem ready_characterization {n : Nat} (e : Fin n → Fin n → Bool)
    (input : Fin n → Setup n) (t : Nat) (u : Fin n) (agg : Contributors n)
    (hres : (run (protocol e) input t u).result = some agg) :
    allChildrenReceived (input u).children (run (protocol e) input t u).received = true ∧
    agg = buildAggregate u (input u).children (run (protocol e) input t u).received := by
  induction t with
  | zero =>
    dsimp only [run, protocol] at hres
    split at hres
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      injection hres with heq
      exact ⟨hcond.2, heq.symm⟩
    · simp at hres
  | succ t ih =>
    rw [run_succ_result] at hres
    dsimp only [nextResult] at hres
    cases hprev : (run (protocol e) input t u).result with
    | some agg₀ =>
      rw [hprev] at hres
      dsimp only at hres
      injection hres with heq
      subst heq
      obtain ⟨hall, hagg⟩ := ih hprev
      have hrec_eq : ∀ c, (input u).children c = true →
          (run (protocol e) input (t + 1) u).received c =
            (run (protocol e) input t u).received c := by
        intro c hc
        have hsome := (allChildrenReceived_iff _ _).mp hall c hc
        cases hr : (run (protocol e) input t u).received c with
        | none => simp [hr] at hsome
        | some agg_c => exact received_persistent_step e input t u c agg_c hr
      refine ⟨?_, ?_⟩
      · apply (allChildrenReceived_iff _ _).mpr
        intro c hc
        rw [hrec_eq c hc]
        exact (allChildrenReceived_iff _ _).mp hall c hc
      · rw [hagg]
        exact buildAggregate_congr u (input u).children _ _ (fun c hc => (hrec_eq c hc).symm)
    | none =>
      rw [hprev] at hres
      dsimp only at hres
      split at hres
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        injection hres with heq
        rw [children_const] at hcond heq
        exact ⟨hcond.2, heq.symm⟩
      · simp at hres

/-- No premature report: a node can only become ready once every registered child
is ready and has delivered its matching payload. -/
theorem ready_implies_all_children_ready {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t : Nat) (u : Fin n) (agg : Contributors n)
    (hres : (config e r D t u).result = some agg)
    {c : Fin n} (hc : TreeBroadcast.childPort e r D u c = true) :
    ∃ agg_c, (config e r D t u).received c = some agg_c ∧
      (config e r D t c).result = some agg_c := by
  have ⟨hall, _⟩ := ready_characterization e (setupInput e r D) t u agg hres
  have hsome := (allChildrenReceived_iff _ _).mp hall c hc
  cases hrec : (config e r D t u).received c with
  | none => simp [hrec] at hsome
  | some agg_c =>
    have ⟨_, _, _, hres_c⟩ :=
      received_implies_child_sent e (setupInput e r D) t u c agg_c hrec
    exact ⟨agg_c, rfl, hres_c⟩

/-- Soundness: every contributor reported by a ready node lies in its rooted subtree. -/
theorem ready_agg_sound {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t : Nat) :
    ∀ u agg, (config e r D t u).result = some agg →
      ∀ x, agg x = true → InSubtree e r D u x := by
  induction t with
  | zero =>
    intro u agg hres x hx
    have ⟨_, hagg⟩ := ready_characterization e (setupInput e r D) 0 u agg hres
    rw [hagg] at hx
    rcases (buildAggregate_iff u _ _ x).mp hx with heq | ⟨c, _, agg_c, hnone, _⟩
    · subst x
      exact InSubtree.refl u
    · simp [protocol] at hnone
  | succ t ih =>
    intro u agg hres x hx
    have ⟨_, hagg⟩ := ready_characterization e (setupInput e r D) (t + 1) u agg hres
    rw [hagg] at hx
    rcases (buildAggregate_iff u _ _ x).mp hx with heq | ⟨c, hc, agg_c, hrec, hax⟩
    · subst x
      exact InSubtree.refl u
    · have ⟨_, hres_c⟩ :=
        received_succ_implies_child_ready e (setupInput e r D) t u c agg_c hrec
      exact InSubtree.step hc (ih c agg_c hres_c x hax)

/-- Completeness: every node in a ready node's rooted subtree is included in its aggregate. -/
theorem ready_agg_complete {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t : Nat) {u x : Fin n} (hsub : InSubtree e r D u x) :
    ∀ agg, (config e r D t u).result = some agg → agg x = true := by
  induction hsub with
  | refl v =>
    intro agg hres
    have ⟨_, hagg⟩ := ready_characterization e (setupInput e r D) t v agg hres
    rw [hagg]
    exact (buildAggregate_iff v _ _ v).mpr (Or.inl rfl)
  | @step u c x hc _ ih =>
    intro agg hres
    have ⟨hall, hagg⟩ := ready_characterization e (setupInput e r D) t u agg hres
    have hsome := (allChildrenReceived_iff _ _).mp hall c hc
    cases hrec : (config e r D t u).received c with
    | none => simp [hrec] at hsome
    | some agg_c =>
      have ⟨_, _, _, hres_c⟩ :=
        received_implies_child_sent e (setupInput e r D) t u c agg_c hrec
      have hcx : agg_c x = true := ih agg_c hres_c
      rw [hagg]
      exact (buildAggregate_iff u _ _ x).mpr (Or.inr ⟨c, hc, agg_c, hrec, hcx⟩)

/-- Exact subtree characterization for any ready node at any round `t`. -/
theorem ready_agg_iff_inSubtree {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t : Nat) (u : Fin n) (agg : Contributors n)
    (hres : (config e r D t u).result = some agg) (x : Fin n) :
    agg x = true ↔ InSubtree e r D u x :=
  ⟨ready_agg_sound e r D t u agg hres x,
   fun hsub => ready_agg_complete e r D t hsub agg hres⟩

/-- At any round `t`, if the root is ready with `agg`, then `agg` contains precisely
the reachable component (demonstrating both exact coverage and no premature root report). -/
theorem root_result_iff_reachable {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D)
    (t : Nat) (agg : Contributors n)
    (hres : (config e r D t r).result = some agg) (x : Fin n) :
    agg x = true ↔ Reachable e r x :=
  (ready_agg_iff_inSubtree e r D t r agg hres x).trans
    (inSubtree_root_iff_reachable e r D symm cover x)

/-! ## Progress: Leaves at 0, Single-Round Child Delivery, Root Ready by D -/

/-- Every marked leaf (including an isolated or singleton root) is ready at boundary 0. -/
theorem leaf_ready_zero {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) (v : Fin n)
    (hmarked : (run (BFS.protocol e r) (fun _ => ()) D v).marked = true)
    (hleaf : ∀ c : Fin n, TreeBroadcast.childPort e r D v c = false) :
    (config e r D 0 v).result = some (fun x => x == v) := by
  have hall : allChildrenReceived (TreeBroadcast.childPort e r D v) (fun _ => none) = true := by
    apply (allChildrenReceived_iff _ _).mpr
    intro c hc
    rw [hleaf c] at hc
    contradiction
  have hagg :
      buildAggregate v (TreeBroadcast.childPort e r D v) (fun _ => none) = (fun x => x == v) := by
    funext x
    cases hb : buildAggregate v (TreeBroadcast.childPort e r D v) (fun _ => none) x with
    | false =>
      cases hx : (x == v) with
      | false => rfl
      | true =>
        have htrue :=
          (buildAggregate_iff v (TreeBroadcast.childPort e r D v) (fun _ => none) x).mpr
            (Or.inl (by simpa using hx))
        rw [hb] at htrue
        contradiction
    | true =>
      rcases (buildAggregate_iff v (TreeBroadcast.childPort e r D v) (fun _ => none) x).mp hb with
        rfl | ⟨c, _, _, hnone, _⟩
      · simp
      · simp at hnone
  change (if (setupInput e r D v).marked &&
      allChildrenReceived (setupInput e r D v).children (fun _ => none) then
      some (buildAggregate v (setupInput e r D v).children (fun _ => none)) else none) = _
  dsimp only [setupInput]
  simp [hmarked, hall, hagg]

/-- A registered child that is ready and has not yet sent delivers its payload in round `t + 1`. -/
theorem first_ready_delivers {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) (u c : Fin n) (agg : Contributors n)
    (hc : TreeBroadcast.childPort e r D u c = true)
    (hres : (config e r D t c).result = some agg)
    (hunsent : (config e r D t c).sent = false) :
    delivery (protocol e) (config e r D t) c u = some agg ∧
    (config e r D (t + 1) u).received c = some agg ∧
    (config e r D (t + 1) c).sent = true := by
  have heuc : e u c = true := TreeBroadcast.cached_edge e r D symm hc
  have hecu : e c u = true := by rw [symm]; exact heuc
  have hpar : (config e r D t c).parent = some u := by
    rw [parent_const]
    exact (childPort_iff_parent e r D symm u c).mp hc
  have hch : (config e r D t u).children c = true := by
    rw [children_const]
    exact hc
  have hdel : delivery (protocol e) (config e r D t) c u = some agg := by
    unfold delivery
    dsimp only [protocol]
    simp [hecu, hunsent, hpar, hres]
  have hrec_none : (config e r D t u).received c = none := by
    cases hru : (config e r D t u).received c with
    | none => rfl
    | some agg₀ =>
      have ⟨_, _, hcs, _⟩ :=
        received_implies_child_sent e (setupInput e r D) t u c agg₀ hru
      rw [hunsent] at hcs
      contradiction
  have hrec' : (config e r D (t + 1) u).received c = some agg := by
    rw [run_succ_received]
    dsimp only [latchReceived]
    rw [hrec_none]
    dsimp only
    simp [hch, hdel]
  have hsent' : (config e r D (t + 1) c).sent = true := by
    rw [run_succ_sent]
    dsimp only [nextSent]
    simp [hres, hpar]
  exact ⟨hdel, hrec', hsent'⟩

/-- Whether a ready child sends in round `t + 1` or already sent earlier, its parent holds its
payload by boundary `t + 1` and its send flag is spent. -/
theorem child_ready_implies_parent_received_succ {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D : Nat) (symm : ∀ a b, e a b = e b a) (t : Nat) (u c : Fin n) (agg : Contributors n)
    (hc : TreeBroadcast.childPort e r D u c = true)
    (hres : (config e r D t c).result = some agg) :
    (config e r D (t + 1) u).received c = some agg ∧
    (config e r D (t + 1) c).sent = true := by
  cases hsent : (config e r D t c).sent with
  | false =>
    obtain ⟨_, hrec', hsent'⟩ := first_ready_delivers e r D symm t u c agg hc hres hsent
    exact ⟨hrec', hsent'⟩
  | true =>
    have hrec_t := sent_implies_parent_received e r D symm t u c hc hsent
    rw [hres] at hrec_t
    exact ⟨received_persistent_step e (setupInput e r D) t u c agg hrec_t,
           sent_persistent_step e (setupInput e r D) t c hsent⟩

/-- Progress invariant: every marked node at shortest depth `d ≥ D - t` is ready at boundary `t`. -/
theorem ready_by_depth {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) :
    ∀ u d, BFS.AtDistance e r u d → d ≤ D → D - t ≤ d →
      isReady (config e r D t u) = true := by
  induction t with
  | zero =>
    intro u d hdist hd_le hge
    have hd_eq : d = D := by omega
    rw [hd_eq] at hdist
    have hmarked : (run (BFS.protocol e r) (fun _ => ()) D u).marked = true :=
      (BFS.marked_iff_walk e r D u).mpr hdist.1
    have hleaf : ∀ c, TreeBroadcast.childPort e r D u c = false :=
      no_child_at_max_depth e r D symm u hdist
    have hres := leaf_ready_zero e r D u hmarked hleaf
    unfold isReady
    rw [hres]
    rfl
  | succ t ih =>
    intro u d hdist hd_le hge
    cases hprev : (config e r D t u).result with
    | some agg =>
      have hres' := result_persistent_step e (setupInput e r D) t u agg hprev
      unfold isReady
      rw [hres']
      rfl
    | none =>
      have hmarked : (config e r D t u).marked = true := by
        rw [marked_const]
        exact (BFS.marked_iff_walk e r D u).mpr (TreeBroadcast.walk_later hdist.1 hd_le)
      have hall :
          allChildrenReceived (config e r D t u).children
            (config e r D (t + 1) u).received = true := by
        rw [children_const]
        apply (allChildrenReceived_iff _ _).mpr
        intro c hc
        obtain ⟨dc, hdc_le, hdu, hdc⟩ := childPort_depth e r D symm hc
        have hdeq : dc = d := atDistance_unique hdu hdist
        rw [hdeq] at hdc hdc_le
        have hc_ready : isReady (config e r D t c) = true :=
          ih c (d + 1) hdc hdc_le (by omega)
        cases hrc : (config e r D t c).result with
        | none => simp [isReady, hrc] at hc_ready
        | some agg_c =>
          have hrec_c :=
            (child_ready_implies_parent_received_succ e r D symm t u c agg_c hc hrc).1
          rw [hrec_c]
          rfl
      rw [run_succ_received] at hall
      unfold isReady
      rw [run_succ_result]
      dsimp only [nextResult]
      rw [hprev]
      dsimp only
      simp [hmarked, hall]

theorem root_ready_by_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) :
    isReady (config e r D D r) = true := by
  apply ready_by_depth e r D symm D r 0
  · exact (atDistance_zero_iff e r r).mpr rfl
  · omega
  · omega

theorem root_ready_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) :
    isReady (config e r D t r) = true :=
  ready_persistent e (setupInput e r D) r ht (root_ready_by_D e r D symm)

/-- Main end-to-end root convergecast theorem: for every `t ≥ D`, the root holds a persistent
observable aggregate containing precisely the reachable vertices. -/
theorem root_convergecast_complete {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) (ht : D ≤ t) :
    ∃ agg, (config e r D t r).result = some agg ∧
      ∀ x : Fin n, agg x = true ↔ Reachable e r x := by
  have hready := root_ready_from_D e r D t symm ht
  cases hres : (config e r D t r).result with
  | none => simp [isReady, hres] at hready
  | some agg =>
    exact ⟨agg, rfl, root_result_iff_reachable e r D symm cover t agg hres⟩

/-- Every marked non-root vertex has spent its unique upward send by boundary `D`. -/
theorem nonroot_sent_by_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (u : Fin n)
    (hpar : (TreeBroadcast.registrationInput e r D u).isSome = true) :
    (config e r D D u).sent = true := by
  have hmarked : (run (BFS.protocol e r) (fun _ => ()) D u).marked = true :=
    TreeBroadcast.parent_some_marked e r u D hpar
  obtain ⟨d, hd_le, hdist, _⟩ := BFS.marked_parent_chain e r u D hmarked
  have hd_pos : d ≠ 0 := by
    intro h0
    rw [h0] at hdist
    have hur : u = r := (atDistance_zero_iff e r u).mp hdist
    subst u
    rw [TreeBroadcast.root_parent_none e r D] at hpar
    simp at hpar
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  have hready : (config e r D k u).result.isSome = true :=
    ready_by_depth e r D symm k u d hdist hd_le (by omega)
  have hpar_k : (config e r D k u).parent.isSome = true := by
    rw [parent_const]
    exact hpar
  have hsent_succ : (config e r D (k + 1) u).sent = true := by
    rw [run_succ_sent]
    dsimp only [nextSent]
    simp [hready, hpar_k]
  exact hk ▸ hsent_succ

/-! ## Send-Once, Quiet Behavior, and Exact R - 1 Traffic -/

/-- Every node sends at most one message across the entire execution, to a single destination
in a single round. -/
theorem send_once {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (t₁ t₂ : Nat) (u v₁ v₂ : Fin n) (m₁ m₂ : Contributors n)
    (h₁ : delivery (protocol e) (config e r D t₁) u v₁ = some m₁)
    (h₂ : delivery (protocol e) (config e r D t₂) u v₂ = some m₂) :
    t₁ = t₂ ∧ v₁ = v₂ ∧ m₁ = m₂ := by
  obtain ⟨_, hns₁, hpar₁, hres₁⟩ := delivery_some_inv e (setupInput e r D) t₁ u v₁ m₁ h₁
  obtain ⟨_, hns₂, hpar₂, hres₂⟩ := delivery_some_inv e (setupInput e r D) t₂ u v₂ m₂ h₂
  have hsent₁ : (config e r D (t₁ + 1) u).sent = true := by
    rw [run_succ_sent]
    dsimp only [nextSent]
    have hp : (config e r D t₁ u).parent = some v₁ := by rw [parent_const]; exact hpar₁
    simp [hres₁, hp]
  have hsent₂ : (config e r D (t₂ + 1) u).sent = true := by
    rw [run_succ_sent]
    dsimp only [nextSent]
    have hp : (config e r D t₂ u).parent = some v₂ := by rw [parent_const]; exact hpar₂
    simp [hres₂, hp]
  have ht : t₁ = t₂ := by
    by_cases hlt : t₁ < t₂
    · have hs := sent_persistent e (setupInput e r D) u (show t₁ + 1 ≤ t₂ by omega) hsent₁
      rw [hns₂] at hs
      contradiction
    · by_cases hgt : t₂ < t₁
      · have hs := sent_persistent e (setupInput e r D) u (show t₂ + 1 ≤ t₁ by omega) hsent₂
        rw [hns₁] at hs
        contradiction
      · omega
  subst ht
  rw [hpar₁] at hpar₂
  injection hpar₂ with hv
  rw [hres₁] at hres₂
  injection hres₂ with hm
  exact ⟨rfl, hv, hm⟩

theorem delivery_isSome_eq {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) (u v : Fin n) :
    (delivery (protocol e) (config e r D t) u v).isSome =
      (!(config e r D t u).sent && (config e r D t u).result.isSome &&
        ((config e r D t u).parent == some v)) := by
  change (if e u v then
    if !(config e r D t u).sent && ((config e r D t u).parent == some v)
    then (config e r D t u).result else none else none).isSome = _
  by_cases hp : (config e r D t u).parent = some v
  · have hp_bfs : (run (BFS.protocol e r) (fun _ => ()) D u).parent = some v :=
      (parent_const e (setupInput e r D) t u).symm.trans hp
    have he : e u v = true := (symm u v).trans (BFS.parent_edge e r D v u hp_bfs)
    cases (config e r D t u).sent <;> simp [hp, he]
  · cases e u v <;> simp [hp]

private theorem spent_step_toNat {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) (u v : Fin n) :
    ((config e r D t u).sent && ((config e r D t u).parent == some v)).toNat +
      (delivery (protocol e) (config e r D t) u v).isSome.toNat =
    ((config e r D (t + 1) u).sent && ((config e r D (t + 1) u).parent == some v)).toNat := by
  rw [delivery_isSome_eq e r D symm t u v, run_succ_sent, run_succ_parent]
  dsimp only [nextSent]
  cases hp : (config e r D t u).parent with
  | none => simp
  | some p =>
    by_cases hv : p = v
    · subst hv
      cases hs : (config e r D t u).sent <;>
        cases hr : (config e r D t u).result <;> simp
    · have hb : (p == v) = false := by simpa using hv
      simp [hb]

private theorem spent_eq_childPort_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D t : Nat) (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) (u v : Fin n) :
    ((config e r D t u).sent && ((config e r D t u).parent == some v)) =
      TreeBroadcast.childPort e r D v u := by
  cases hc : TreeBroadcast.childPort e r D v u with
  | true =>
    have hp : TreeBroadcast.registrationInput e r D u = some v :=
      (childPort_iff_parent e r D symm v u).mp hc
    have hsent_D : (config e r D D u).sent = true :=
      nonroot_sent_by_D e r D symm u (by simp [hp])
    have hsent_t : (config e r D t u).sent = true :=
      sent_persistent e (setupInput e r D) u ht hsent_D
    have hp_t : (config e r D t u).parent = some v := by
      rw [parent_const]
      exact hp
    simp [hsent_t, hp_t]
  | false =>
    have hne : ((config e r D t u).parent == some v) = false := by
      cases hpar : ((config e r D t u).parent == some v)
      · rfl
      · have hp : (run (BFS.protocol e r) (fun _ => ()) D u).parent = some v := by
          simpa only [beq_iff_eq, parent_const, setupInput, TreeBroadcast.registrationInput] using hpar
        have hct := (childPort_iff_parent e r D symm v u).mpr hp
        rw [hc] at hct
        contradiction
    simp [hne]

/-- Cumulative number of actual deliveries along ordered pair `(u, v)` during `t` rounds. -/
def edgeSends {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) (u v : Fin n) :
    Nat → Nat
  | 0 => 0
  | t + 1 => edgeSends e r D u v t +
      (delivery (protocol e) (config e r D t) u v).isSome.toNat

theorem edgeSends_eq_spent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (u v : Fin n) (t : Nat) :
    edgeSends e r D u v t =
      ((config e r D t u).sent && ((config e r D t u).parent == some v)).toNat := by
  induction t with
  | zero =>
    simp [edgeSends, config, run, protocol]
  | succ t ih =>
    rw [edgeSends, ih]
    exact spent_step_toNat e r D symm t u v

theorem edgeSends_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) (u v : Fin n) :
    edgeSends e r D u v t = (TreeBroadcast.childPort e r D v u).toNat := by
  rw [edgeSends_eq_spent e r D symm u v t, spent_eq_childPort_from_D e r D t symm ht u v]

private abbrev allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

private theorem occupied_false {α : Type} (xs : List α) :
    occupied xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ _ => simp [occupied]

private theorem occupied_congr {α : Type} (xs : List α) {f g : α → Bool}
    (h : ∀ x, f x = g x) : occupied xs f = occupied xs g := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem occupied_mono {α : Type} (xs : List α) (a b : α → Bool)
    (h : ∀ x, a x = true → b x = true) : occupied xs a ≤ occupied xs b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x
    cases ha : a x <;> cases hb : b x <;> simp_all [occupied] <;> omega

private theorem count_split {α : Type} (ports : List α) (a b c : α → Bool)
    (h : ∀ p, (a p).toNat + (b p).toNat = (c p).toNat) :
    occupied ports a + occupied ports b = occupied ports c := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p
    cases ha : a p <;> cases hb : b p <;> cases hc : c p <;>
      simp_all [occupied] <;> omega

private def total {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem sum_zero {α : Type} (xs : List α) :
    (xs.map (fun _ => 0 : α → Nat)).sum = 0 := by
  induction xs <;> simp_all

private theorem swap_totals {n : Nat} (f : Fin n → Fin n → Nat) :
    total (fun u => total (f u)) = total (fun v => total (fun u => f u v)) := by
  have swap (xs : List (Fin n)) :
      (xs.map (fun u => total (f u))).sum = total (fun v => (xs.map (fun u => f u v)).sum) := by
    induction xs with
    | nil => simp [total, sum_zero]
    | cons u xs ih => simp only [List.map_cons, List.sum_cons, ih]; exact (sum_add _ _ _).symm
  exact swap _

private theorem sum_occupancy {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => (p x).toNat)).sum = occupied xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [occupied] <;> omega

private theorem slots_total {n : Nat} (p : Fin n → Fin n → Bool) :
    occupied (allPairs n) (fun uv => p uv.1 uv.2) =
      total (fun u => total (fun v => (p u v).toNat)) := by
  unfold allPairs occupied
  rw [← List.countP_eq_length_filter, List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply, List.countP_map]
  rw [List.countP_eq_length_filter]
  exact (sum_occupancy _ (p u)).symm

private theorem occupied_swap {n : Nat} (p : Fin n → Fin n → Bool) :
    occupied (allPairs n) (fun uv => p uv.2 uv.1) =
      occupied (allPairs n) (fun uv => p uv.1 uv.2) := by
  rw [slots_total (fun u v => p v u), slots_total p, swap_totals]

/-- At any boundary `t`, cumulative actual deliveries equal the number of spent parent edges. -/
theorem messages_eq_spent {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ a b, e a b = e b a) (t : Nat) :
    messages (protocol e) (setupInput e r D) t =
      occupied (allPairs n)
        (fun uv => (config e r D t uv.1).sent && ((config e r D t uv.1).parent == some uv.2)) := by
  induction t with
  | zero =>
    change 0 = occupied (allPairs n) (fun _ => false)
    exact (occupied_false (allPairs n)).symm
  | succ t ih =>
    rw [messages, ih]
    unfold roundMessages
    apply count_split
    rintro ⟨u, v⟩
    exact spent_step_toNat e r D symm t u v

/-- Cumulative convergecast traffic never exceeds `R - 1` at any round. -/
theorem messages_le_total {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) :
    messages (protocol e) (setupInput e r D) t ≤ TreeBroadcast.reachableCount e r - 1 := by
  rw [messages_eq_spent e r D symm t]
  have hle :
      occupied (allPairs n)
        (fun uv => (config e r D t uv.1).sent && ((config e r D t uv.1).parent == some uv.2)) ≤
      occupied (allPairs n) (fun uv => TreeBroadcast.childPort e r D uv.2 uv.1) := by
    apply occupied_mono
    rintro ⟨u, v⟩ h
    simp only [Bool.and_eq_true] at h
    have hp : (run (BFS.protocol e r) (fun _ => ()) D u).parent = some v := by
      simpa only [beq_iff_eq, parent_const, setupInput, TreeBroadcast.registrationInput] using h.2
    exact (childPort_iff_parent e r D symm v u).mpr hp
  rw [occupied_swap (TreeBroadcast.childPort e r D)] at hle
  have hEdges :
      occupied (allPairs n) (fun uv => TreeBroadcast.childPort e r D uv.1 uv.2) =
        BFS.edgesFrom (TreeBroadcast.childPort e r D) (fun _ => true) := by
    unfold BFS.edgesFrom
    apply occupied_congr
    rintro ⟨u, v⟩
    simp
  rw [hEdges, TreeBroadcast.cached_edges_count e r D symm cover] at hle
  exact hle

/-- Exact total traffic: by boundary `D` and at every later boundary `t ≥ D`,
the convergecast has performed precisely `R - 1` actual deliveries. -/
theorem messages_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (cover : BFS.CoversReachable e r D) (ht : D ≤ t) :
    messages (protocol e) (setupInput e r D) t = TreeBroadcast.reachableCount e r - 1 := by
  rw [messages_eq_spent e r D symm t]
  rw [occupied_congr (allPairs n) (fun uv => spent_eq_childPort_from_D e r D t symm ht uv.1 uv.2)]
  rw [occupied_swap (TreeBroadcast.childPort e r D)]
  have hEdges :
      occupied (allPairs n) (fun uv => TreeBroadcast.childPort e r D uv.1 uv.2) =
        BFS.edgesFrom (TreeBroadcast.childPort e r D) (fun _ => true) := by
    unfold BFS.edgesFrom
    apply occupied_congr
    rintro ⟨u, v⟩
    simp
  rw [hEdges]
  exact TreeBroadcast.cached_edges_count e r D symm cover

/-- No message is delivered on any pair in any round starting at or after `D`. -/
theorem delivery_quiet_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) (u v : Fin n) :
    delivery (protocol e) (config e r D t) u v = none := by
  rw [← Option.isNone_iff_eq_none, ← Option.isSome_eq_false_iff]
  rw [delivery_isSome_eq e r D symm t u v]
  by_cases hp : (config e r D t u).parent = some v
  · have hinput : (TreeBroadcast.registrationInput e r D u).isSome = true := by
      have hpar : TreeBroadcast.registrationInput e r D u = some v :=
        (parent_const e (setupInput e r D) t u).symm.trans hp
      simp [hpar]
    have hsent := sent_persistent e (setupInput e r D) u ht
      (nonroot_sent_by_D e r D symm u hinput)
    simp [hsent]
  · simp [hp]

/-- Every round starting at or after `D` incurs zero messages. -/
theorem quiet_from_D {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (symm : ∀ a b, e a b = e b a) (ht : D ≤ t) :
    roundMessages (protocol e) (config e r D t) = 0 := by
  unfold roundMessages
  rw [occupied_congr (allPairs n) (fun uv => by
    rw [delivery_quiet_from_D e r D t symm ht uv.1 uv.2])]
  exact occupied_false (allPairs n)

end DistributedAlgorithms.TreeConvergecast
