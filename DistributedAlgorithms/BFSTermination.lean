import DistributedAlgorithms.Synchronous
import DistributedAlgorithms.BFS
import DistributedAlgorithms.BFSParents
import DistributedAlgorithms.BFSTraffic

namespace DistributedAlgorithms.BFSTermination

open DistributedAlgorithms.Synchronous

/-!
# Synchronous BFS with Local Accept/Reject Replies and Child-Done Termination

A single `Synchronous.Protocol` runs from round 0 with no supplied depth, cutoff,
or global termination test. Three fixed phases repeat uniformly:
- `search`: active BFS frontier broadcasts `.search`; `BFS.protocol.update` advances
  BFS state and records occupied incoming search ports.
- `reply`: every recipient of a search in the immediately preceding round replies on
  the reverse port with `.reply true` iff the sender is its selected BFS parent, and
  `.reply false` otherwise; replies are latched monotonically.
- `report`: a done nonroot that has not yet reported sends `.done` once to its
  selected parent and sets `reported`; recipients latch child-done receipts and
  recompute `done` from spent BFS, full outgoing-port replies, and child-done receipts.

Logical boundary `k` corresponds to physical round `3 * k` (phase `.search`).
-/

/-- Local 3-round serialization phase, initialized uniformly to `.search`. -/
inductive Phase where
  | search
  | reply
  | report
  deriving DecidableEq, Repr

/-- Single-tag physical messages sent per port per round. -/
inductive Message where
  | search
  | reply (isParent : Bool)
  | done
  deriving DecidableEq, Repr

/-- Local process state. `outPort` holds the process's local outgoing adjacency input. -/
structure State (n : Nat) where
  phase : Phase
  outPort : Fin n → Bool
  bfs : BFS.State n
  inSearch : Fin n → Bool
  reply : Fin n → Option Bool
  childDone : Fin n → Bool
  done : Bool
  reported : Bool

/-- Symmetry of the underlying bidirectional communication graph. -/
def Symmetric {n : Nat} (edge : Fin n → Fin n → Bool) : Prop :=
  ∀ u v : Fin n, edge u v = true → edge v u = true

theorem Symmetric.eq {n : Nat} {edge : Fin n → Fin n → Bool} (h : Symmetric edge)
    (u v : Fin n) : edge u v = edge v u := by
  cases huv : edge u v <;> cases hvu : edge v u
  · rfl
  · have := h v u hvu; rw [huv] at this; contradiction
  · have := h u v huv; rw [hvu] at this; contradiction
  · rfl

/-- Project search messages from a physical inbox into a `BFS.protocol` inbox. -/
def searchInbox {n : Nat} (inbox : Fin n → Option Message) : Fin n → Option Unit :=
  fun u =>
    match inbox u with
    | some .search => some ()
    | _ => none

def hasSearch (m : Option Message) : Bool :=
  match m with
  | some .search => true
  | _ => false

def hasDone (m : Option Message) : Bool :=
  match m with
  | some .done => true
  | _ => false

/-- True iff `p = some dst`. -/
def isParentPort {n : Nat} (p : Option (Fin n)) (dst : Fin n) : Bool :=
  match p with
  | some u => u == dst
  | none => false

theorem isParentPort_eq_true {n : Nat} (p : Option (Fin n)) (dst : Fin n) :
    isParentPort p dst = true ↔ p = some dst := by
  cases p with
  | none => simp [isParentPort]
  | some u =>
    simp [isParentPort, beq_iff_eq]

theorem isParentPort_eq_false {n : Nat} (p : Option (Fin n)) (dst : Fin n) :
    isParentPort p dst = false ↔ p ≠ some dst := by
  cases h : isParentPort p dst with
  | false =>
    simp only [true_iff]
    intro heq
    have := (isParentPort_eq_true p dst).mpr heq
    rw [h] at this
    contradiction
  | true =>
    simp [(isParentPort_eq_true p dst).mp h]

/-- A BFS vertex is spent once it is marked and no longer in the active frontier. -/
def spent {n : Nat} (s : BFS.State n) : Bool :=
  s.marked && !s.active

/-- Outgoing port `w` is locally satisfied if it is absent, replied non-child, or
replied child and has reported `.done`. -/
def portSatisfied {n : Nat} (outPort : Fin n → Bool) (reply : Fin n → Option Bool)
    (childDone : Fin n → Bool) (w : Fin n) : Bool :=
  if outPort w then
    match reply w with
    | none => false
    | some false => true
    | some true => childDone w
  else
    true

/-- Local completion check evaluated during the report phase using newly latched receipts. -/
def readyDone {n : Nat} (s : State n) (childDone' : Fin n → Bool) : Bool :=
  spent s.bfs && (List.finRange n).all (portSatisfied s.outPort s.reply childDone')

def initState {n : Nat} (root v : Fin n) (adj : Fin n → Bool) : State n where
  phase := .search
  outPort := adj
  bfs := (BFS.protocol (fun _ _ => false) root).init v ()
  inSearch := fun _ => false
  reply := fun _ => none
  childDone := fun _ => false
  done := false
  reported := false

def sendMsg {n : Nat} (_v : Fin n) (s : State n) (dst : Fin n) : Option Message :=
  match s.phase with
  | .search =>
    if s.bfs.active then some .search else none
  | .reply =>
    if s.inSearch dst then some (.reply (isParentPort s.bfs.parent dst)) else none
  | .report =>
    if s.done && !s.reported && isParentPort s.bfs.parent dst then some .done else none

def updateState {n : Nat} (root : Fin n)
    (v : Fin n) (s : State n) (inbox : Fin n → Option Message) : State n :=
  match s.phase with
  | .search =>
    { s with
      phase := .reply
      bfs := (BFS.protocol (fun _ _ => false) root).update v s.bfs (searchInbox inbox)
      inSearch := fun u => hasSearch (inbox u) }
  | .reply =>
    { s with
      phase := .report
      inSearch := fun _ => false
      reply := fun u =>
        match s.reply u with
        | some b => some b
        | none =>
          match inbox u with
          | some (.reply b) => some b
          | _ => none }
  | .report =>
    let childDone' := fun u => s.childDone u || hasDone (inbox u)
    { s with
      phase := .search
      childDone := childDone'
      done := s.done || readyDone s childDone'
      reported := s.reported || (s.done && s.bfs.parent.isSome) }

/-- The single synchronous protocol running from time zero. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n (Fin n → Bool) (State n) Message where
  edge := edge
  init := initState root
  send := sendMsg
  update := updateState root

/-- Physical execution where each vertex's local input is its outgoing adjacency mask. -/
def runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Nat → Fin n → State n :=
  run (protocol edge root) edge

/-- Reference BFS execution. -/
def bfsRun {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Nat → Fin n → BFS.State n :=
  run (BFS.protocol edge root) (fun _ => ())

/-! ## Named Three-Round Macrostep Execution -/

def searchRound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) : Fin n → State n :=
  round (protocol edge root) s

def replyRound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) : Fin n → State n :=
  round (protocol edge root) s

def reportRound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) : Fin n → State n :=
  round (protocol edge root) s

def macroStep {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) : Fin n → State n :=
  reportRound edge root (replyRound edge root (searchRound edge root s))

def macroRun {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Nat → Fin n → State n
  | 0 => fun v => (protocol edge root).init v (edge v)
  | k + 1 => macroStep edge root (macroRun edge root k)

def afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) : Fin n → State n :=
  searchRound edge root (macroRun edge root k)

def afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) : Fin n → State n :=
  replyRound edge root (afterSearch edge root k)

theorem macroRun_eq_runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat) :
    macroRun edge root k = runTerm edge root (3 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmul : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [hmul]
    change reportRound edge root (replyRound edge root (searchRound edge root (macroRun edge root k))) =
      round (protocol edge root) (round (protocol edge root) (round (protocol edge root) (runTerm edge root (3 * k))))
    rw [ih]
    rfl

theorem afterSearch_eq_runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat) :
    afterSearch edge root k = runTerm edge root (3 * k + 1) := by
  change round (protocol edge root) (macroRun edge root k) =
    round (protocol edge root) (runTerm edge root (3 * k))
  rw [macroRun_eq_runTerm]

theorem afterReply_eq_runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (k : Nat) :
    afterReply edge root k = runTerm edge root (3 * k + 2) := by
  change round (protocol edge root) (afterSearch edge root k) =
    round (protocol edge root) (runTerm edge root (3 * k + 1))
  rw [afterSearch_eq_runTerm]

/-! ## Phase and Local Topology Invariants -/

theorem outPort_invariant {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) : (runTerm edge root t v).outPort = edge v := by
  have hall : ∀ s, (∀ u, (s u).outPort = edge u) →
      ∀ u, (round (protocol edge root) s u).outPort = edge u := by
    intro s hs u
    change (updateState root u (s u) _).outPort = edge u
    cases hph : (s u).phase <;> simp [updateState, hph, hs u]
  exact run_invariant (protocol edge root) edge (fun s => ∀ u, (s u).outPort = edge u)
    (fun _ => rfl) hall t v

theorem macroRun_outPort {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (macroRun edge root k v).outPort = edge v := by
  rw [macroRun_eq_runTerm]
  exact outPort_invariant edge root (3 * k) v

theorem afterSearch_outPort {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (afterSearch edge root k v).outPort = edge v := by
  rw [afterSearch_eq_runTerm]
  exact outPort_invariant edge root (3 * k + 1) v

theorem afterReply_outPort {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (afterReply edge root k v).outPort = edge v := by
  rw [afterReply_eq_runTerm]
  exact outPort_invariant edge root (3 * k + 2) v

theorem phase_macroRun {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (macroRun edge root k v).phase = .search := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (afterSearch edge root k v).phase = .reply := by
      change (updateState root v (macroRun edge root k v) _).phase = .reply
      simp [updateState, ih]
    have h2 : (afterReply edge root k v).phase = .report := by
      change (updateState root v (afterSearch edge root k v) _).phase = .report
      simp [updateState, h1]
    change (updateState root v (afterReply edge root k v) _).phase = .search
    simp [updateState, h2]

theorem phase_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (afterSearch edge root k v).phase = .reply := by
  change (updateState root v (macroRun edge root k v) _).phase = .reply
  simp [updateState, phase_macroRun edge root k v]

theorem phase_afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) : (afterReply edge root k v).phase = .report := by
  change (updateState root v (afterSearch edge root k v) _).phase = .report
  simp [updateState, phase_afterSearch edge root k v]

/-! ## Reusable BFS Properties (Active-Only-Once, Spent, Parent Chains) -/

theorem bfs_marked_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {a b : Nat} (h : a ≤ b) (hm : (bfsRun edge root a v).marked = true) :
    (bfsRun edge root b v).marked = true := by
  induction h with
  | refl => exact hm
  | step _ ih => exact BFS.marked_persistent edge root v _ ih

theorem bfs_unmarked_parent_none {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (hm : (bfsRun edge root k v).marked = false) :
    (bfsRun edge root k v).parent = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := bfsRun edge root k
    have hm' : (step (BFS.protocol edge root) s v).marked = false := hm
    change (step (BFS.protocol edge root) s v).parent = none
    let res := if (s v).marked then { s v with active := false }
      else match BFS.firstSender (fun u => delivery (BFS.protocol edge root) s u v) with
        | none => s v
        | some u => ⟨true, true, some u⟩
    change res.marked = false at hm'
    change res.parent = none
    cases hmk : (s v).marked with
    | true =>
      simp [res, hmk] at hm'
    | false =>
      cases hf : BFS.firstSender (fun u => delivery (BFS.protocol edge root) s u v) with
      | none =>
        simp only [res, hmk, hf, Bool.false_eq_true, reduceIte]
        exact ih hmk
      | some u =>
        simp [res, hmk, hf] at hm'

theorem bfs_active_iff_atDistance {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (bfsRun edge root k v).active = true ↔ BFS.AtDistance edge root v k := by
  constructor
  · intro hact
    apply (BFS.first_marked_iff edge root k v).mp
    refine ⟨BFS.active_marked edge root v k hact, ?_⟩
    intro j hj
    cases k with
    | zero => omega
    | succ m =>
      apply Bool.eq_false_iff.mpr
      intro hmj
      have hmm : (bfsRun edge root m v).marked = true :=
        bfs_marked_mono edge root v (by omega) hmj
      have hact' : (step (BFS.protocol edge root) (bfsRun edge root m) v).active = true := hact
      simp [step, BFS.protocol, hmm] at hact'
  · intro hdist
    obtain ⟨hmark, hearly⟩ := (BFS.first_marked_iff edge root k v).mpr hdist
    cases k with
    | zero =>
      simpa [bfsRun, run, BFS.protocol] using hmark
    | succ m =>
      exact BFS.newly_marked_active edge root (bfsRun edge root m) v (hearly m (by omega)) hmark

theorem bfs_atDistance_unique {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {d₁ d₂ : Nat} (h₁ : BFS.AtDistance edge root v d₁) (h₂ : BFS.AtDistance edge root v d₂) :
    d₁ = d₂ := by
  by_cases hlt : d₁ < d₂
  · exact False.elim (h₂.2 d₁ hlt h₁.1)
  · by_cases hgt : d₂ < d₁
    · exact False.elim (h₁.2 d₂ hgt h₂.1)
    · omega

/-- Active-only-once: each vertex is in the BFS active frontier in at most one logical round. -/
theorem bfs_active_unique {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {j k : Nat} (hj : (bfsRun edge root j v).active = true)
    (hk : (bfsRun edge root k v).active = true) : j = k :=
  bfs_atDistance_unique edge root v
    ((bfs_active_iff_atDistance edge root j v).mp hj)
    ((bfs_active_iff_atDistance edge root k v).mp hk)

theorem bfs_spent_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n) :
    spent (bfsRun edge root 0 v) = false := by
  cases hv : (v == root) <;> simp [spent, bfsRun, run, BFS.protocol, hv]

theorem bfs_spent_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    spent (bfsRun edge root (k + 1) v) = (bfsRun edge root k v).marked := by
  let s := bfsRun edge root k
  let res := if (s v).marked then { s v with active := false }
    else match BFS.firstSender (fun u => delivery (BFS.protocol edge root) s u v) with
      | none => s v
      | some u => ⟨true, true, some u⟩
  change spent res = (s v).marked
  cases hm : (s v).marked with
  | true =>
    simp [spent, res, hm]
  | false =>
    cases hf : BFS.firstSender (fun u => delivery (BFS.protocol edge root) s u v) with
    | none => simp [spent, res, hm, hf]
    | some u => simp [spent, res, hm, hf]

theorem bfs_spent_iff_exists_active {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    spent (bfsRun edge root k v) = true ↔ ∃ j < k, (bfsRun edge root j v).active = true := by
  constructor
  · intro hsp
    cases k with
    | zero =>
      rw [bfs_spent_zero] at hsp
      contradiction
    | succ m =>
      rw [bfs_spent_succ] at hsp
      obtain ⟨d, hle, hdist, _⟩ := BFS.marked_parent_chain edge root v m hsp
      exact ⟨d, by omega, (bfs_active_iff_atDistance edge root d v).mpr hdist⟩
  · rintro ⟨j, hj, hact⟩
    cases k with
    | zero => omega
    | succ m =>
      rw [bfs_spent_succ]
      exact bfs_marked_mono edge root v (by omega) (BFS.active_marked edge root v j hact)

theorem bfs_spent_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {a b : Nat} (hle : a ≤ b) (hsp : spent (bfsRun edge root a v) = true) :
    spent (bfsRun edge root b v) = true := by
  obtain ⟨j, hj, hact⟩ := (bfs_spent_iff_exists_active edge root a v).mp hsp
  exact (bfs_spent_iff_exists_active edge root b v).mpr ⟨j, by omega, hact⟩

theorem bfs_spent_marked {n : Nat} {s : BFS.State n} (h : spent s = true) : s.marked = true := by
  cases hm : s.marked <;> simp_all [spent]

theorem bfs_parent_marked {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (w v : Fin n) (hpar : (bfsRun edge root k w).parent = some v) :
    (bfsRun edge root k w).marked = true := by
  cases hm : (bfsRun edge root k w).marked with
  | true => rfl
  | false =>
    rw [bfs_unmarked_parent_none edge root k w hm] at hpar
    contradiction

theorem bfs_marked_parent_isSome_iff {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (hmark : (bfsRun edge root k v).marked = true) :
    (bfsRun edge root k v).parent.isSome = true ↔ v ≠ root := by
  constructor
  · intro hsome heq
    subst heq
    rw [bfsRun, BFS.root_parent] at hsome
    contradiction
  · intro hne
    obtain ⟨d, _, _, hchain⟩ := BFS.marked_parent_chain edge root v k hmark
    cases hchain with
    | root => exact False.elim (hne rfl)
    | child hpar _ _ =>
      rw [bfsRun, hpar]
      rfl

theorem bfs_parent_child_active {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (w v : Fin n) (hpar : (bfsRun edge root k w).parent = some v) :
    ∃ d < k, BFS.AtDistance edge root v d ∧ BFS.AtDistance edge root w (d + 1) ∧ edge v w = true := by
  have hmark : (bfsRun edge root k w).marked = true := bfs_parent_marked edge root k w v hpar
  obtain ⟨d', hle, hdist, _⟩ := BFS.marked_parent_chain edge root w k hmark
  cases d' with
  | zero =>
    cases hdist.1 with
    | seed _ hs =>
      have hr : w = root := by simpa using hs
      subst hr
      rw [bfsRun, BFS.root_parent] at hpar
      contradiction
  | succ d =>
    obtain ⟨u, hup, _, hedge, hudist⟩ := BFS.parent_at_discovery edge root w d hdist
    have hmark_d : (bfsRun edge root (d + 1) w).marked = true :=
      (BFS.marked_iff_walk edge root (d + 1) w).mpr hdist.1
    have hstab : (bfsRun edge root k w).parent = (bfsRun edge root (d + 1) w).parent :=
      BFS.parent_stable edge root w hle hmark_d
    change (bfsRun edge root (d + 1) w).parent = some u at hup
    rw [hup] at hstab
    rw [hpar] at hstab
    cases hstab
    exact ⟨d, by omega, hudist, hdist, hedge⟩

theorem bfs_atDistance_root_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    BFS.AtDistance edge root root 0 :=
  ⟨Walk.seed root (by simp), fun _ hk => by omega⟩

theorem walk_mono {n : Nat} {edge : Fin n → Fin n → Bool} {seed : Fin n → Bool}
    {a b : Nat} {v : Fin n} (hle : a ≤ b) (hw : Walk edge seed a v) : Walk edge seed b v := by
  induction hle with
  | refl => exact hw
  | step _ ih => exact Walk.wait ih

theorem atDistance_le_cover {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {D d : Nat} (hcov : BFS.CoversReachable edge root D)
    (hdist : BFS.AtDistance edge root v d) : d ≤ D := by
  by_cases hle : d ≤ D
  · exact hle
  · exact False.elim (hdist.2 D (by omega) (hcov v ⟨d, hdist.1⟩))

/-! ## BFS Projection and Round Delivery Lemmas -/

theorem delivery_search_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v : Fin n) :
    delivery (protocol edge root) (macroRun edge root k) u v =
      if edge u v && (macroRun edge root k u).bfs.active then some .search else none := by
  have hph : (macroRun edge root k u).phase = .search := phase_macroRun edge root k u
  cases he : edge u v <;> cases ha : (macroRun edge root k u).bfs.active <;>
    simp [delivery, protocol, sendMsg, hph, he, ha]

private theorem searchInbox_delivery_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (ih : ∀ u, (macroRun edge root k u).bfs = bfsRun edge root k u) (u v : Fin n) :
    searchInbox (fun w => delivery (protocol edge root) (macroRun edge root k) w v) u =
      delivery (BFS.protocol edge root) (bfsRun edge root k) u v := by
  rw [searchInbox, delivery_search_eq, ih u]
  cases he : edge u v <;> cases ha : (bfsRun edge root k u).active <;>
    simp [delivery, BFS.protocol, he, ha]

private theorem bfs_afterSearch_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (ih : ∀ u, (macroRun edge root k u).bfs = bfsRun edge root k u) (v : Fin n) :
    (afterSearch edge root k v).bfs = bfsRun edge root (k + 1) v := by
  have hph : (macroRun edge root k v).phase = .search := phase_macroRun edge root k v
  have hinb : searchInbox (fun w => delivery (protocol edge root) (macroRun edge root k) w v) =
      fun w => delivery (BFS.protocol edge root) (bfsRun edge root k) w v := by
    funext w
    exact searchInbox_delivery_eq edge root k ih w v
  change (updateState root v (macroRun edge root k v)
    (fun w => delivery (protocol edge root) (macroRun edge root k) w v)).bfs = _
  simp only [updateState, hph, ih v, hinb]
  rfl

/-- BFS projection at logical boundary `k` (physical round `3 * k`). -/
theorem bfs_projection {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (macroRun edge root k v).bfs = bfsRun edge root k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h1 : (afterSearch edge root k v).bfs = bfsRun edge root (k + 1) v :=
      bfs_afterSearch_step edge root k ih v
    have h2 : (afterReply edge root k v).bfs = bfsRun edge root (k + 1) v := by
      have hph := phase_afterSearch edge root k v
      change (updateState root v (afterSearch edge root k v) _).bfs = _
      simp [updateState, hph, h1]
    have hph := phase_afterReply edge root k v
    change (updateState root v (afterReply edge root k v) _).bfs = _
    simp [updateState, hph, h2]

theorem bfs_projection_runTerm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (runTerm edge root (3 * k) v).bfs = bfsRun edge root k v := by
  rw [← macroRun_eq_runTerm]
  exact bfs_projection edge root k v

theorem bfs_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterSearch edge root k v).bfs = bfsRun edge root (k + 1) v :=
  bfs_afterSearch_step edge root k (bfs_projection edge root k) v

theorem bfs_afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterReply edge root k v).bfs = bfsRun edge root (k + 1) v := by
  have hph := phase_afterSearch edge root k v
  change (updateState root v (afterSearch edge root k v) _).bfs = _
  simp [updateState, hph, bfs_afterSearch edge root k v]

/-! ## Field Preservation Across Non-Mutating Phases -/

theorem reply_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterSearch edge root k v).reply = (macroRun edge root k v).reply := by
  have hph := phase_macroRun edge root k v
  change (updateState root v (macroRun edge root k v) _).reply = _
  simp [updateState, hph]

theorem reply_macroRun_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (macroRun edge root (k + 1) v).reply = (afterReply edge root k v).reply := by
  have hph := phase_afterReply edge root k v
  change (updateState root v (afterReply edge root k v) _).reply = _
  simp [updateState, hph]

theorem done_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterSearch edge root k v).done = (macroRun edge root k v).done := by
  have hph := phase_macroRun edge root k v
  change (updateState root v (macroRun edge root k v) _).done = _
  simp [updateState, hph]

theorem done_afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterReply edge root k v).done = (macroRun edge root k v).done := by
  have hph := phase_afterSearch edge root k v
  change (updateState root v (afterSearch edge root k v) _).done = _
  simp [updateState, hph, done_afterSearch]

theorem reported_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterSearch edge root k v).reported = (macroRun edge root k v).reported := by
  have hph := phase_macroRun edge root k v
  change (updateState root v (macroRun edge root k v) _).reported = _
  simp [updateState, hph]

theorem reported_afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterReply edge root k v).reported = (macroRun edge root k v).reported := by
  have hph := phase_afterSearch edge root k v
  change (updateState root v (afterSearch edge root k v) _).reported = _
  simp [updateState, hph, reported_afterSearch]

theorem childDone_afterSearch {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterSearch edge root k v).childDone = (macroRun edge root k v).childDone := by
  have hph := phase_macroRun edge root k v
  change (updateState root v (macroRun edge root k v) _).childDone = _
  simp [updateState, hph]

theorem childDone_afterReply {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (afterReply edge root k v).childDone = (macroRun edge root k v).childDone := by
  have hph := phase_afterSearch edge root k v
  change (updateState root v (afterSearch edge root k v) _).childDone = _
  simp [updateState, hph, childDone_afterSearch]

theorem done_runTerm_eq_macroRun {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (runTerm edge root t v).done = (macroRun edge root (t / 3) v).done := by
  let k := t / 3
  have hcases : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
  change (runTerm edge root t v).done = (macroRun edge root k v).done
  rcases hcases with h | h | h
  · rw [h, ← macroRun_eq_runTerm]
  · rw [h, ← afterSearch_eq_runTerm, done_afterSearch]
  · rw [h, ← afterReply_eq_runTerm, done_afterReply]

/-! ## Search Receipt, Reply, Report, and Completion IFF Invariants -/

theorem inSearch_afterSearch_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v : Fin n) :
    (afterSearch edge root k v).inSearch u = (edge u v && (bfsRun edge root k u).active) := by
  have hph := phase_macroRun edge root k v
  change (updateState root v (macroRun edge root k v)
    (fun w => delivery (protocol edge root) (macroRun edge root k) w v)).inSearch u = _
  simp only [updateState, hph]
  rw [delivery_search_eq, bfs_projection]
  cases he : edge u v <;> cases ha : (bfsRun edge root k u).active <;> simp [hasSearch]

theorem delivery_reply_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v : Fin n) :
    delivery (protocol edge root) (afterSearch edge root k) u v =
      if edge u v && edge v u && (bfsRun edge root k v).active then
        some (.reply (isParentPort (bfsRun edge root (k + 1) u).parent v))
      else none := by
  have hph := phase_afterSearch edge root k u
  have hbfs := bfs_afterSearch edge root k u
  have hin := inSearch_afterSearch_eq edge root k v u
  cases he1 : edge u v <;> cases he2 : edge v u <;> cases ha : (bfsRun edge root k v).active <;>
    simp [delivery, protocol, sendMsg, hph, hbfs, hin, he1, he2, ha]

theorem delivery_reply_isSome_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v : Fin n) :
    (delivery (protocol edge root) (afterSearch edge root k) u v).isSome =
      (edge u v && edge v u && (bfsRun edge root k v).active) := by
  rw [delivery_reply_eq]
  cases he1 : edge u v <;> cases he2 : edge v u <;> cases ha : (bfsRun edge root k v).active <;> simp

theorem delivery_done_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v : Fin n) :
    delivery (protocol edge root) (afterReply edge root k) u v =
      if edge u v && (macroRun edge root k u).done && !(macroRun edge root k u).reported &&
          isParentPort (bfsRun edge root (k + 1) u).parent v then
        some .done
      else none := by
  have hph := phase_afterReply edge root k u
  have hd := done_afterReply edge root k u
  have hr := reported_afterReply edge root k u
  have hbfs := bfs_afterReply edge root k u
  cases he : edge u v <;> cases hdn : (macroRun edge root k u).done <;>
    cases hrep : (macroRun edge root k u).reported <;>
    cases hp : isParentPort (bfsRun edge root (k + 1) u).parent v <;>
    simp [delivery, protocol, sendMsg, hph, hd, hr, hbfs, he, hdn, hrep, hp]

theorem reply_mono_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v w : Fin n) (b : Bool)
    (h : (macroRun edge root k v).reply w = some b) :
    (macroRun edge root (k + 1) v).reply w = some b := by
  rw [reply_macroRun_succ]
  have hph := phase_afterSearch edge root k v
  change (updateState root v (afterSearch edge root k v) _).reply w = some b
  simp [updateState, hph, reply_afterSearch, h]

theorem reply_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {a c : Nat} (hle : a ≤ c) (v w : Fin n) (b : Bool)
    (h : (macroRun edge root a v).reply w = some b) :
    (macroRun edge root c v).reply w = some b := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reply_mono_step edge root _ v w b ih

theorem childDone_mono_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v w : Fin n)
    (h : (macroRun edge root k v).childDone w = true) :
    (macroRun edge root (k + 1) v).childDone w = true := by
  have hph := phase_afterReply edge root k v
  change (updateState root v (afterReply edge root k v) _).childDone w = true
  simp [updateState, hph, childDone_afterReply, h]

theorem childDone_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {a c : Nat} (hle : a ≤ c) (v w : Fin n)
    (h : (macroRun edge root a v).childDone w = true) :
    (macroRun edge root c v).childDone w = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact childDone_mono_step edge root _ v w ih

theorem done_mono_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (h : (macroRun edge root k v).done = true) :
    (macroRun edge root (k + 1) v).done = true := by
  have hph := phase_afterReply edge root k v
  change (updateState root v (afterReply edge root k v) _).done = true
  simp [updateState, hph, done_afterReply, h]

theorem done_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {a c : Nat} (hle : a ≤ c) (v : Fin n) (h : (macroRun edge root a v).done = true) :
    (macroRun edge root c v).done = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact done_mono_step edge root _ v ih

theorem done_runTerm_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (v : Fin n) (h : (runTerm edge root t₁ v).done = true) :
    (runTerm edge root t₂ v).done = true := by
  rw [done_runTerm_eq_macroRun] at h ⊢
  exact done_mono edge root (by omega) v h

theorem reported_mono_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (h : (macroRun edge root k v).reported = true) :
    (macroRun edge root (k + 1) v).reported = true := by
  have hph := phase_afterReply edge root k v
  change (updateState root v (afterReply edge root k v) _).reported = true
  simp [updateState, hph, reported_afterReply, h]

theorem reported_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {a c : Nat} (hle : a ≤ c) (v : Fin n) (h : (macroRun edge root a v).reported = true) :
    (macroRun edge root c v).reported = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reported_mono_step edge root _ v ih

/-- Exact reply provenance: `v` has latched reply `b` from `w` by boundary `k` iff
`v` was active in some earlier search round `j < k` across bidirectional edges `(v, w)`
and `(w, v)` and `w`'s updated BFS parent at `j + 1` matched `v` with value `b`. -/
theorem reply_iff {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v w : Fin n) (b : Bool) :
    (macroRun edge root k v).reply w = some b ↔
      ∃ j < k, edge w v = true ∧ edge v w = true ∧
        (bfsRun edge root j v).active = true ∧
        isParentPort (bfsRun edge root (j + 1) w).parent v = b := by
  induction k generalizing b with
  | zero =>
    constructor
    · intro h; simp [macroRun, protocol, initState] at h
    · rintro ⟨j, hj, _⟩; omega
  | succ k ih =>
    rw [reply_macroRun_succ]
    have hph := phase_afterSearch edge root k v
    change (updateState root v (afterSearch edge root k v)
      (fun u => delivery (protocol edge root) (afterSearch edge root k) u v)).reply w = some b ↔ _
    simp only [updateState, hph, reply_afterSearch]
    cases hprev : (macroRun edge root k v).reply w with
    | some b₀ =>
      obtain ⟨j₀, hj₀, h1, h2, hact₀, hpar₀⟩ := (ih b₀).mp hprev
      constructor
      · intro heq
        cases heq
        exact ⟨j₀, by omega, h1, h2, hact₀, hpar₀⟩
      · rintro ⟨j, hj, _, _, hact, hpar⟩
        have hjeq : j₀ = j := bfs_active_unique edge root v hact₀ hact
        subst hjeq
        exact congrArg some (hpar₀.symm.trans hpar)
    | none =>
      rw [delivery_reply_eq]
      constructor
      · intro hmat
        have hreply : edge w v = true ∧ edge v w = true ∧
            (bfsRun edge root k v).active = true ∧
            isParentPort (bfsRun edge root (k + 1) w).parent v = b := by
          cases hwv : edge w v <;> cases hvw : edge v w <;>
            cases hact : (bfsRun edge root k v).active <;> simp_all
        exact ⟨k, by omega, hreply⟩
      · rintro ⟨j, hj, hwv, hvw, hact, hpar⟩
        by_cases hlt : j < k
        · have hsome : (macroRun edge root k v).reply w = some b :=
            (ih b).mpr ⟨j, hlt, hwv, hvw, hact, hpar⟩
          rw [hprev] at hsome
          contradiction
        · have hjk : j = k := by omega
          subst hjk
          simp [hwv, hvw, hact, hpar]

/-- A settled reply from `w` to `v` certifies both directed edges, that `v` is spent,
that `w` is marked, and that `w`'s parent at every later snapshot `m ≥ k` matches `b`. -/
theorem reply_implies_marked_and_parent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v w : Fin n) (b : Bool)
    (h : (macroRun edge root k v).reply w = some b) :
    edge v w = true ∧ edge w v = true ∧ spent (bfsRun edge root k v) = true ∧
      (bfsRun edge root k w).marked = true ∧
      ∀ m ≥ k, isParentPort (bfsRun edge root m w).parent v = b := by
  obtain ⟨j, hj, hwv, hvw, hact, hpar⟩ := (reply_iff edge root k v w b).mp h
  have hsp : spent (bfsRun edge root k v) = true :=
    (bfs_spent_iff_exists_active edge root k v).mpr ⟨j, hj, hact⟩
  have hmark_j1 : (bfsRun edge root (j + 1) w).marked = true :=
    (BFS.step_marked_iff edge root (bfsRun edge root j) w).mpr (Or.inr ⟨v, hvw, hact⟩)
  have hmark_k : (bfsRun edge root k w).marked = true :=
    bfs_marked_mono edge root w (by omega) hmark_j1
  refine ⟨hvw, hwv, hsp, hmark_k, ?_⟩
  intro m hm
  have hstab : (bfsRun edge root m w).parent = (bfsRun edge root (j + 1) w).parent :=
    BFS.parent_stable edge root w (by omega) hmark_j1
  rw [hstab, hpar]

/-- On a symmetric graph, once `v` is spent, every outgoing neighbor `w` has already
replied with the exact parent indicator for `v`. -/
theorem reply_of_spent_symm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) (k : Nat) (v w : Fin n)
    (hsp : spent (bfsRun edge root k v) = true) (hvw : edge v w = true) :
    (macroRun edge root k v).reply w =
      some (isParentPort (bfsRun edge root k w).parent v) := by
  obtain ⟨j, hj, hact⟩ := (bfs_spent_iff_exists_active edge root k v).mp hsp
  have hwv : edge w v = true := hsym v w hvw
  have hmark_j1 : (bfsRun edge root (j + 1) w).marked = true :=
    (BFS.step_marked_iff edge root (bfsRun edge root j) w).mpr (Or.inr ⟨v, hvw, hact⟩)
  have hstab : (bfsRun edge root k w).parent = (bfsRun edge root (j + 1) w).parent :=
    BFS.parent_stable edge root w (by omega) hmark_j1
  apply (reply_iff edge root k v w _).mpr
  exact ⟨j, hj, hwv, hvw, hact, by rw [hstab]⟩

private theorem readyDone_mono_step {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n)
    (h : readyDone (macroRun edge root k v) (macroRun edge root k v).childDone = true) :
    readyDone (macroRun edge root (k + 1) v) (macroRun edge root (k + 1) v).childDone = true := by
  simp only [readyDone, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [bfs_projection] at h ⊢
    exact bfs_spent_mono edge root v (Nat.le_succ k) h.1
  · intro w hw
    have hpw := h.2 w hw
    rw [macroRun_outPort] at hpw ⊢
    cases he : edge v w with
    | false => simp [portSatisfied, he]
    | true =>
      simp only [portSatisfied, he, reduceIte] at hpw ⊢
      cases hr : (macroRun edge root k v).reply w with
      | none => simp [hr] at hpw
      | some b =>
        have hr' := reply_mono_step edge root k v w b hr
        rw [hr] at hpw
        rw [hr']
        cases b with
        | false => rfl
        | true => exact childDone_mono_step edge root k v w hpw

/-- Exact characterization of `done` at every logical boundary. -/
theorem done_iff_readyDone {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (macroRun edge root k v).done = true ↔
      readyDone (macroRun edge root k v) (macroRun edge root k v).childDone = true := by
  induction k with
  | zero =>
    have hsp : spent (macroRun edge root 0 v).bfs = false := by
      rw [bfs_projection]
      exact bfs_spent_zero edge root v
    have hd : (macroRun edge root 0 v).done = false := rfl
    simp [hd, readyDone, hsp]
  | succ k ih =>
    have hph := phase_afterReply edge root k v
    have hready_eq : readyDone (afterReply edge root k v) (macroRun edge root (k + 1) v).childDone =
        readyDone (macroRun edge root (k + 1) v) (macroRun edge root (k + 1) v).childDone := by
      simp only [readyDone, afterReply_outPort, macroRun_outPort, bfs_afterReply, bfs_projection,
        reply_macroRun_succ]
    have hdone_eq : (macroRun edge root (k + 1) v).done =
        ((macroRun edge root k v).done ||
          readyDone (macroRun edge root (k + 1) v) (macroRun edge root (k + 1) v).childDone) := by
      rw [← hready_eq]
      change (updateState root v (afterReply edge root k v)
        (fun u => delivery (protocol edge root) (afterReply edge root k) u v)).done = _
      have hchild : (macroRun edge root (k + 1) v).childDone =
          fun u => (afterReply edge root k v).childDone u ||
            hasDone (delivery (protocol edge root) (afterReply edge root k) u v) := by
        change (updateState root v (afterReply edge root k v)
          (fun u => delivery (protocol edge root) (afterReply edge root k) u v)).childDone = _
        simp only [updateState, hph]
      simp only [updateState, hph, done_afterReply, hchild]
    rw [hdone_eq, Bool.or_eq_true]
    constructor
    · rintro (hd | hr)
      · exact readyDone_mono_step edge root k v (ih.mp hd)
      · exact hr
    · intro hr
      exact Or.inr hr

theorem done_implies_spent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (hd : (macroRun edge root k v).done = true) :
    spent (bfsRun edge root k v) = true := by
  have hr := (done_iff_readyDone edge root k v).mp hd
  simp only [readyDone, Bool.and_eq_true] at hr
  rw [← bfs_projection]
  exact hr.1

theorem done_implies_marked {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (hd : (macroRun edge root k v).done = true) :
    (bfsRun edge root k v).marked = true :=
  bfs_spent_marked (done_implies_spent edge root k v hd)

/-- Unmarked processes cannot latch `done`. -/
theorem unmarked_not_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) (hu : (bfsRun edge root k v).marked = false) :
    (macroRun edge root k v).done = false := by
  cases hd : (macroRun edge root k v).done with
  | false => rfl
  | true =>
    have hm := done_implies_marked edge root k v hd
    rw [hu] at hm
    contradiction

/-- Exact provenance of `reported`: latched iff `v` is a nonroot that was already `done`
at some strictly earlier boundary. -/
theorem reported_iff {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v : Fin n) :
    (macroRun edge root k v).reported = true ↔
      ∃ j < k, (macroRun edge root j v).done = true ∧ v ≠ root := by
  induction k with
  | zero =>
    constructor
    · intro h; simp [macroRun, protocol, initState] at h
    · rintro ⟨j, hj, _⟩; omega
  | succ k ih =>
    have hph := phase_afterReply edge root k v
    have hrep_eq : (macroRun edge root (k + 1) v).reported =
        ((macroRun edge root k v).reported ||
          ((macroRun edge root k v).done && (bfsRun edge root (k + 1) v).parent.isSome)) := by
      change (updateState root v (afterReply edge root k v) _).reported = _
      simp [updateState, hph, reported_afterReply, done_afterReply, bfs_afterReply]
    rw [hrep_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (hprev | ⟨hd, hps⟩)
      · obtain ⟨j, hj, hdj, hne⟩ := ih.mp hprev
        exact ⟨j, by omega, hdj, hne⟩
      · have hmark : (bfsRun edge root (k + 1) v).marked = true :=
          bfs_marked_mono edge root v (Nat.le_succ k) (done_implies_marked edge root k v hd)
        have hne : v ≠ root := (bfs_marked_parent_isSome_iff edge root (k + 1) v hmark).mp hps
        exact ⟨k, by omega, hd, hne⟩
    · rintro ⟨j, hj, hdj, hne⟩
      by_cases hlt : j < k
      · exact Or.inl (ih.mpr ⟨j, hlt, hdj, hne⟩)
      · have hjk : j = k := by omega
        subst j
        have hmark : (bfsRun edge root (k + 1) v).marked = true :=
          bfs_marked_mono edge root v (Nat.le_succ k) (done_implies_marked edge root k v hdj)
        have hps : (bfsRun edge root (k + 1) v).parent.isSome = true :=
          (bfs_marked_parent_isSome_iff edge root (k + 1) v hmark).mpr hne
        exact Or.inr ⟨hdj, hps⟩

/-- Exact provenance of `childDone`: `v` has received `.done` from `w` by boundary `k` iff
edge `(w, v)` exists, `w` has sent its report by `k`, and `v` is `w`'s selected parent. -/
theorem childDone_iff {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (v w : Fin n) :
    (macroRun edge root k v).childDone w = true ↔
      edge w v = true ∧ (macroRun edge root k w).reported = true ∧
        (bfsRun edge root k w).parent = some v := by
  induction k with
  | zero =>
    simp [macroRun, protocol, initState]
  | succ k ih =>
    have hph := phase_afterReply edge root k v
    have hcd_eq : (macroRun edge root (k + 1) v).childDone w =
        ((macroRun edge root k v).childDone w ||
          hasDone (delivery (protocol edge root) (afterReply edge root k) w v)) := by
      change (updateState root v (afterReply edge root k v)
          (fun x => delivery (protocol edge root) (afterReply edge root k) x v)).childDone w = _
      simp only [updateState, hph, childDone_afterReply]
    rw [hcd_eq, Bool.or_eq_true, delivery_done_eq]
    constructor
    · rintro (hprev | hnew)
      · obtain ⟨hwv, hrep, hpar⟩ := ih.mp hprev
        have hmark : (bfsRun edge root k w).marked = true :=
          bfs_parent_marked edge root k w v hpar
        have hpar' : (bfsRun edge root (k + 1) w).parent = some v := by
          exact (BFS.parent_persistent edge root w k hmark).trans hpar
        exact ⟨hwv, reported_mono_step edge root k w hrep, hpar'⟩
      · cases hwv : edge w v <;> cases hdn : (macroRun edge root k w).done <;>
          cases hrep : (macroRun edge root k w).reported <;>
          cases hp : isParentPort (bfsRun edge root (k + 1) w).parent v <;>
          simp_all [hasDone]
        have hpar' : (bfsRun edge root (k + 1) w).parent = some v :=
          (isParentPort_eq_true _ v).mp hp
        have hne : w ≠ root := by
          intro hr
          subst hr
          rw [bfsRun, BFS.root_parent] at hpar'
          contradiction
        have hrep' : (macroRun edge root (k + 1) w).reported = true :=
          (reported_iff edge root (k + 1) w).mpr ⟨k, by omega, hdn, hne⟩
        exact ⟨hrep', hpar'⟩
    · rintro ⟨hwv, hrep', hpar'⟩
      cases hrep : (macroRun edge root k w).reported with
      | true =>
        obtain ⟨j, hj, hdj, _⟩ := (reported_iff edge root k w).mp hrep
        have hdk : (macroRun edge root k w).done = true := done_mono edge root (by omega) w hdj
        have hmark : (bfsRun edge root k w).marked = true := done_implies_marked edge root k w hdk
        have hpar : (bfsRun edge root k w).parent = some v := by
          exact (BFS.parent_persistent edge root w k hmark).symm.trans hpar'
        exact Or.inl (ih.mpr ⟨hwv, hrep, hpar⟩)
      | false =>
        obtain ⟨j, hj, hdj, hne⟩ := (reported_iff edge root (k + 1) w).mp hrep'
        have hdk : (macroRun edge root k w).done = true := by
          by_cases hlt : j < k
          · have hrk : (macroRun edge root k w).reported = true :=
              (reported_iff edge root k w).mpr ⟨j, hlt, hdj, hne⟩
            rw [hrep] at hrk
            contradiction
          · have hjk : j = k := by omega
            subst hjk
            exact hdj
        have hp : isParentPort (bfsRun edge root (k + 1) w).parent v = true :=
          (isParentPort_eq_true _ v).mpr hpar'
        exact Or.inr (by simp [hwv, hdk, hp, hasDone])

/-! ## Safety: Root Completion Implies Global Reachable Completion -/

/-- Walk down any stable final parent chain from a done root at boundary `k`. -/
theorem safety_parent_chain {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k M : Nat) (hle : k ≤ M)
    (hroot : (macroRun edge root k root).done = true)
    (v : Fin n) (d : Nat)
    (hchain : BFS.ParentChain edge root (bfsRun edge root M) v d) :
    (macroRun edge root k v).done = true := by
  induction hchain with
  | root => exact hroot
  | @child p v _ hpar hedge _ ih =>
    have hp_ready := (done_iff_readyDone edge root k p).mp ih
    simp only [readyDone, Bool.and_eq_true, List.all_eq_true] at hp_ready
    have hport := hp_ready.2 v (List.mem_finRange v)
    rw [macroRun_outPort] at hport
    simp only [portSatisfied, hedge, reduceIte] at hport
    cases hrep : (macroRun edge root k p).reply v with
    | none =>
      simp [hrep] at hport
    | some b =>
      have hparent_match := (reply_implies_marked_and_parent edge root k p v b hrep).2.2.2.2 M hle
      have hb : b = true := by
        rw [← hparent_match]
        exact (isParentPort_eq_true _ p).mpr hpar
      subst hb
      rw [hrep] at hport
      have hrep_v : (macroRun edge root k v).reported = true :=
        ((childDone_iff edge root k p v).mp hport).2.1
      obtain ⟨j, hj, hdj, _⟩ := (reported_iff edge root k v).mp hrep_v
      exact done_mono edge root (by omega) v hdj

/-- Safety at logical boundary `k`: if the root is done, then every reachable vertex is
done, marked, spent, has settled replies for all outgoing neighbors, and has child-done
receipts for all actual BFS children. Holds even without assuming symmetry. -/
theorem safety_all_reachable_done_boundary {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (hroot : (macroRun edge root k root).done = true)
    (v : Fin n) (hreach : ∃ t, Walk edge (fun x => x == root) t v) :
    (macroRun edge root k v).done = true ∧
      (bfsRun edge root k v).marked = true ∧
      spent (bfsRun edge root k v) = true ∧
      (∀ w, edge v w = true →
        (macroRun edge root k v).reply w = some (isParentPort (bfsRun edge root k w).parent v)) ∧
      (∀ w, edge v w = true → (bfsRun edge root k w).parent = some v →
        (macroRun edge root k v).childDone w = true) := by
  obtain ⟨D, hcov⟩ := BFS.exists_cover edge root
  have hwD : Walk edge (fun x => x == root) D v := hcov v hreach
  have hmD : (bfsRun edge root D v).marked = true :=
    (BFS.marked_iff_walk edge root D v).mpr hwD
  obtain ⟨d, hdle, hdist, _⟩ := BFS.marked_parent_chain edge root v D hmD
  let M := max k D
  have hchain : BFS.ParentChain edge root (bfsRun edge root M) v d :=
    BFS.parent_chain_to_root edge root v d M hdist (by omega)
  have hdone : (macroRun edge root k v).done = true :=
    safety_parent_chain edge root k M (Nat.le_max_left k D) hroot v d hchain
  have hspent : spent (bfsRun edge root k v) = true := done_implies_spent edge root k v hdone
  have hmarked : (bfsRun edge root k v).marked = true := bfs_spent_marked hspent
  have hready := (done_iff_readyDone edge root k v).mp hdone
  simp only [readyDone, Bool.and_eq_true, List.all_eq_true] at hready
  have hreplies : ∀ w, edge v w = true →
      (macroRun edge root k v).reply w = some (isParentPort (bfsRun edge root k w).parent v) := by
    intro w hvw
    have hport := hready.2 w (List.mem_finRange w)
    rw [macroRun_outPort] at hport
    simp only [portSatisfied, hvw, reduceIte] at hport
    cases hr : (macroRun edge root k v).reply w with
    | none => simp [hr] at hport
    | some b =>
      have hmatch := (reply_implies_marked_and_parent edge root k v w b hr).2.2.2.2 k (Nat.le_refl k)
      rw [hmatch]
  have hchildren : ∀ w, edge v w = true → (bfsRun edge root k w).parent = some v →
      (macroRun edge root k v).childDone w = true := by
    intro w hvw hpar
    have hport := hready.2 w (List.mem_finRange w)
    rw [macroRun_outPort] at hport
    simp only [portSatisfied, hvw, reduceIte] at hport
    have hr := hreplies w hvw
    have hpt : isParentPort (bfsRun edge root k w).parent v = true :=
      (isParentPort_eq_true _ v).mpr hpar
    rw [hpt] at hr
    rw [hr] at hport
    exact hport
  exact ⟨hdone, hmarked, hspent, hreplies, hchildren⟩

/-- Safety at any physical round `t`: once the root latches `done`, every reachable vertex
is `done`, marked, and spent. -/
theorem safety_all_reachable_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (hroot : (runTerm edge root t root).done = true)
    (v : Fin n) (hreach : ∃ j, Walk edge (fun x => x == root) j v) :
    (runTerm edge root t v).done = true ∧
      (runTerm edge root t v).bfs.marked = true ∧
      spent (runTerm edge root t v).bfs = true := by
  rw [done_runTerm_eq_macroRun] at hroot
  have hsafe := safety_all_reachable_done_boundary edge root (t / 3) hroot v hreach
  have hdone : (runTerm edge root t v).done = true := by
    rw [done_runTerm_eq_macroRun]
    exact hsafe.1
  let k := t / 3
  have hcases : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by omega
  have hsp : spent (runTerm edge root t v).bfs = true := by
    rcases hcases with h | h | h
    · rw [h, ← macroRun_eq_runTerm, bfs_projection]
      exact hsafe.2.2.1
    · rw [h, ← afterSearch_eq_runTerm, bfs_afterSearch]
      exact bfs_spent_mono edge root v (Nat.le_succ k) hsafe.2.2.1
    · rw [h, ← afterReply_eq_runTerm, bfs_afterReply]
      exact bfs_spent_mono edge root v (Nat.le_succ k) hsafe.2.2.1
  exact ⟨hdone, bfs_spent_marked hsp, hsp⟩

/-- Root completion is persistent across all subsequent physical rounds. -/
theorem root_done_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (hroot : (runTerm edge root t₁ root).done = true) :
    (runTerm edge root t₂ root).done = true :=
  done_runTerm_mono edge root hle root hroot

/-! ## Liveness: Explicit `3 * (2 * D + 1)` Physical-Round Bound -/

/-- Reverse-depth induction: a vertex at shortest distance `D - m` (with `m ≤ D`) is
`done` by logical boundary `D + m + 1` (equivalently `2 * D - d + 1`). -/
theorem done_by_reverse_depth {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D) :
    ∀ m ≤ D, ∀ v : Fin n, BFS.AtDistance edge root v (D - m) →
      (macroRun edge root (D + m + 1) v).done = true := by
  intro m
  induction m with
  | zero =>
    intro _ v hdist
    have hact : (bfsRun edge root D v).active = true :=
      (bfs_active_iff_atDistance edge root D v).mpr (by simpa using hdist)
    have hsp : spent (bfsRun edge root (D + 0 + 1) v) = true :=
      (bfs_spent_iff_exists_active edge root (D + 0 + 1) v).mpr ⟨D, by omega, hact⟩
    apply (done_iff_readyDone edge root (D + 0 + 1) v).mpr
    simp only [readyDone, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by rw [bfs_projection]; exact hsp, ?_⟩
    intro w _
    rw [macroRun_outPort]
    cases hvw : edge v w with
    | false => simp [portSatisfied, hvw]
    | true =>
      simp only [portSatisfied, hvw, reduceIte]
      rw [reply_of_spent_symm edge root hsym (D + 0 + 1) v w hsp hvw]
      cases hp : isParentPort (bfsRun edge root (D + 0 + 1) w).parent v with
      | false => rfl
      | true =>
        have hpar : (bfsRun edge root (D + 0 + 1) w).parent = some v :=
          (isParentPort_eq_true _ v).mp hp
        obtain ⟨d', _, hvdist, hwdist, _⟩ := bfs_parent_child_active edge root (D + 0 + 1) w v hpar
        have hd' : d' = D := bfs_atDistance_unique edge root v hvdist (by simpa using hdist)
        subst d'
        have hle : D + 1 ≤ D := atDistance_le_cover edge root w hcov hwdist
        omega
  | succ m ih =>
    intro hmle v hdist
    let d := D - (m + 1)
    let k := D + (m + 1) + 1
    have hact : (bfsRun edge root d v).active = true :=
      (bfs_active_iff_atDistance edge root d v).mpr hdist
    have hsp : spent (bfsRun edge root k v) = true :=
      (bfs_spent_iff_exists_active edge root k v).mpr ⟨d, by omega, hact⟩
    apply (done_iff_readyDone edge root k v).mpr
    simp only [readyDone, Bool.and_eq_true, List.all_eq_true]
    refine ⟨by rw [bfs_projection]; exact hsp, ?_⟩
    intro w _
    rw [macroRun_outPort]
    cases hvw : edge v w with
    | false => simp [portSatisfied, hvw]
    | true =>
      simp only [portSatisfied, hvw, reduceIte]
      rw [reply_of_spent_symm edge root hsym k v w hsp hvw]
      cases hp : isParentPort (bfsRun edge root k w).parent v with
      | false => rfl
      | true =>
        have hpar : (bfsRun edge root k w).parent = some v :=
          (isParentPort_eq_true _ v).mp hp
        obtain ⟨d', _, hvdist, hwdist, _⟩ := bfs_parent_child_active edge root k w v hpar
        have hd' : d' = d := bfs_atDistance_unique edge root v hvdist hdist
        subst hd'
        have hdm : d + 1 = D - m := by omega
        have hwdist' : BFS.AtDistance edge root w (D - m) := by simpa [hdm] using hwdist
        have hwdone : (macroRun edge root (D + m + 1) w).done = true :=
          ih (by omega) w hwdist'
        have hne : w ≠ root := by
          intro hr
          subst w
          have h0 : d + 1 = 0 :=
            bfs_atDistance_unique edge root root hwdist (bfs_atDistance_root_zero edge root)
          omega
        have hwrep : (macroRun edge root k w).reported = true :=
          (reported_iff edge root k w).mpr ⟨D + m + 1, by omega, hwdone, hne⟩
        exact (childDone_iff edge root k v w).mpr ⟨hsym v w hvw, hwrep, hpar⟩

theorem liveness_boundary {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (k : Nat) (hk : 2 * D + 1 ≤ k) :
    (macroRun edge root k root).done = true := by
  have hroot_d : BFS.AtDistance edge root root (D - D) := by
    simpa using bfs_atDistance_root_zero edge root
  have hdone : (macroRun edge root (D + D + 1) root).done = true :=
    done_by_reverse_depth edge root D hsym hcov D (Nat.le_refl D) root hroot_d
  exact done_mono edge root (by omega) root hdone

/-- Explicit physical-round liveness bound: on any symmetric graph covered within `D`
hops, the root is `done` at every physical round `t ≥ 3 * (2 * D + 1)`. -/
theorem liveness_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) :
    (runTerm edge root t root).done = true := by
  rw [done_runTerm_eq_macroRun]
  exact liveness_boundary edge root D hsym hcov (t / 3) (by omega)

/-- Unconditional existential termination on every finite symmetric graph. -/
theorem liveness_exists {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) :
    ∃ T : Nat, ∀ t ≥ T, (runTerm edge root t root).done = true := by
  obtain ⟨D, hcov⟩ := BFS.exists_cover edge root
  exact ⟨3 * (2 * D + 1), liveness_bound edge root D hsym hcov⟩

/-! ## Finite-List Counting Utilities for Exact Traffic Accounting -/

def allPorts (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

private def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

private theorem occupied_cons {α : Type} (x : α) (xs : List α) (f : α → Bool) :
    occupied (x :: xs) f = (f x).toNat + occupied xs f := by
  cases hf : f x <;> simp [occupied, hf] <;> omega

private theorem occupied_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) : occupied xs f = occupied xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [occupied_cons, occupied_cons,
        h x (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]

private theorem occupied_map {α β : Type} (xs : List α) (g : α → β) (f : β → Bool) :
    occupied (xs.map g) f = occupied xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, occupied_cons, ih]

private theorem occupied_eq_zero {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x ∈ xs, f x = false) : occupied xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [occupied_cons, h x (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]
    rfl

private theorem occupied_eq_zero_iff {α : Type} (xs : List α) (f : α → Bool) :
    occupied xs f = 0 ↔ ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil => simp [occupied]
  | cons x xs ih =>
    rw [occupied_cons]
    cases hf : f x with
    | true =>
      constructor
      · intro h; simp at h
      · intro h; have := h x (List.mem_cons.mpr (Or.inl rfl)); rw [hf] at this; contradiction
    | false =>
      simp only [Bool.toNat_false, Nat.zero_add, ih]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hf
        · exact h y hy
      · intro h y hy
        exact h y (List.mem_cons.mpr (Or.inr hy))

private theorem occupied_mono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) : occupied xs f ≤ occupied xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [occupied_cons, occupied_cons]
    have hrest := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    cases hf : f x <;> cases hg : g x <;> simp_all <;> omega

private theorem occupied_eq_sumNat {α : Type} (xs : List α) (f : α → Bool) :
    occupied xs f = sumNat (xs.map (fun x => (f x).toNat)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [occupied_cons, List.map_cons, sumNat, ih]

private theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.cons_append, sumNat, ih]
    omega

private theorem sumNat_map_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumNat (xs.map f) = sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNat]
    rw [h x (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]

private theorem sumNat_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumNat (xs.map (fun x => f x + g x)) = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih]
    omega

private theorem sumNat_map_zero {α : Type} (xs : List α) :
    sumNat (xs.map (fun _ => 0)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.map_cons, sumNat, ih]

private theorem sumNat_map_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat ((xs.map g).map f) = sumNat (xs.map (fun x => f (g x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih]

private theorem sumNat_map_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sumNat ((xs.flatMap g).map f) = sumNat (xs.map (fun x => sumNat ((g x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, sumNat_append, sumNat, ih]

private theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (fun y => f x y)))) =
      sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat, sumNat_map_zero]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih]
    exact (sumNat_map_add ys (fun y => f x y) (fun y => sumNat (xs.map (fun x' => f x' y)))).symm

private theorem sumNat_allPorts {n : Nat} (f : Fin n → Fin n → Nat) :
    sumNat ((allPorts n).map (fun uv => f uv.1 uv.2)) =
      sumNat ((List.finRange n).map (fun u => sumNat ((List.finRange n).map (fun v => f u v)))) := by
  unfold allPorts
  rw [sumNat_map_flatMap]
  apply sumNat_map_congr
  intro u _
  exact sumNat_map_map (List.finRange n) (fun v => (u, v)) (fun uv => f uv.1 uv.2)

private theorem sumNat_allPorts_swap {n : Nat} (f : Fin n → Fin n → Nat) :
    sumNat ((allPorts n).map (fun uv => f uv.2 uv.1)) =
      sumNat ((allPorts n).map (fun uv => f uv.1 uv.2)) := by
  rw [sumNat_allPorts (fun u v => f v u), sumNat_allPorts f, sumNat_swap]

private theorem mem_allPorts {n : Nat} (u v : Fin n) : (u, v) ∈ allPorts n := by
  simp only [allPorts, List.mem_flatMap, List.mem_map]
  exact ⟨u, List.mem_finRange u, v, List.mem_finRange v, rfl⟩

private theorem occupied_finRange_beq {n : Nat} (p : Fin n) :
    occupied (List.finRange n) (fun v => v == p) = 1 := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [List.finRange_succ, occupied_cons, occupied_map]
    match p with
    | ⟨0, _⟩ =>
      change ((0 : Fin (n + 1)) == 0).toNat +
        occupied (List.finRange n) (fun q => q.succ == 0) = 1
      have h0 : occupied (List.finRange n) (fun q => q.succ == (0 : Fin (n + 1))) = 0 := by
        apply occupied_eq_zero
        intro q _
        have hne : q.succ ≠ (0 : Fin (n + 1)) := by
          intro heq
          have hv := congrArg Fin.val heq
          simp at hv
        exact beq_eq_false_iff_ne.mpr hne
      rw [h0]
      rfl
    | ⟨k + 1, hk⟩ =>
      let p' : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hne0 : ((0 : Fin (n + 1)) == ⟨k + 1, hk⟩) = false := by
        have hne : (0 : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          simp at hv
        exact beq_eq_false_iff_ne.mpr hne
      have hcongr : occupied (List.finRange n) (fun q => q.succ == ⟨k + 1, hk⟩) =
          occupied (List.finRange n) (fun q => q == p') := by
        apply occupied_congr
        intro q _
        by_cases hq : q.val = k
        · have h1 : q = p' := Fin.ext hq
          have h2 : q.succ = ⟨k + 1, hk⟩ := Fin.ext (by simp [hq])
          rw [h2, h1]
          simp
        · have h1 : q ≠ p' := fun heq => hq (congrArg Fin.val heq)
          have h2 : q.succ ≠ ⟨k + 1, hk⟩ := fun heq => hq (by
            have hv := congrArg Fin.val heq
            simp at hv
            omega)
          rw [beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h1]
      rw [hne0, hcongr, ih p']
      rfl

/-! ## Actual Per-Port Sends, Cumulative Traffic, and Silence -/

/-- Actual cumulative delivered messages on directed port `(u, v)` through `t` physical rounds. -/
def edgeSends {n : Nat} (edge : Fin n → Fin n → Bool) (root u v : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 => edgeSends edge root u v t +
      (delivery (protocol edge root) (runTerm edge root t) u v).isSome.toNat

theorem edgeSends_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root u v : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    edgeSends edge root u v t₁ ≤ edgeSends edge root u v t₂ := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [edgeSends]
    omega

/-- Exact per-port send characterization at every logical boundary `3 * k` (no symmetry needed):
at most one search, at most one reply, and at most one done report (to the selected parent). -/
theorem edgeSends_boundary {n : Nat} (edge : Fin n → Fin n → Bool) (root u v : Fin n) (k : Nat) :
    edgeSends edge root u v (3 * k) =
      (edge u v && spent (bfsRun edge root k u)).toNat +
      (edge u v && edge v u && spent (bfsRun edge root k v)).toNat +
      ((macroRun edge root k v).childDone u).toNat := by
  induction k with
  | zero =>
    simp [edgeSends, bfs_spent_zero, macroRun, protocol, initState]
  | succ k ih =>
    have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [h3, edgeSends, edgeSends, edgeSends, ih]
    rw [← afterReply_eq_runTerm, ← afterSearch_eq_runTerm, ← macroRun_eq_runTerm]
    have hsearch : (edge u v && spent (bfsRun edge root k u)).toNat +
        (delivery (protocol edge root) (macroRun edge root k) u v).isSome.toNat =
        (edge u v && spent (bfsRun edge root (k + 1) u)).toNat := by
      rw [delivery_search_eq, bfs_projection, bfs_spent_succ]
      have hact : (bfsRun edge root k u).active = true → (bfsRun edge root k u).marked = true :=
        BFS.active_marked edge root u k
      cases he : edge u v <;> cases hm : (bfsRun edge root k u).marked <;>
        cases ha : (bfsRun edge root k u).active <;> simp_all [spent]
    have hreply : (edge u v && edge v u && spent (bfsRun edge root k v)).toNat +
        (delivery (protocol edge root) (afterSearch edge root k) u v).isSome.toNat =
        (edge u v && edge v u && spent (bfsRun edge root (k + 1) v)).toNat := by
      rw [delivery_reply_isSome_eq, bfs_spent_succ]
      have hact : (bfsRun edge root k v).active = true → (bfsRun edge root k v).marked = true :=
        BFS.active_marked edge root v k
      cases he1 : edge u v <;> cases he2 : edge v u <;>
        cases hm : (bfsRun edge root k v).marked <;>
        cases ha : (bfsRun edge root k v).active <;> simp_all [spent]
    have hreport : ((macroRun edge root k v).childDone u).toNat +
        (delivery (protocol edge root) (afterReply edge root k) u v).isSome.toNat =
        ((macroRun edge root (k + 1) v).childDone u).toNat := by
      have hph := phase_afterReply edge root k v
      have hcd_next : (macroRun edge root (k + 1) v).childDone u =
          ((macroRun edge root k v).childDone u ||
            hasDone (delivery (protocol edge root) (afterReply edge root k) u v)) := by
        change (updateState root v (afterReply edge root k v)
          (fun x => delivery (protocol edge root) (afterReply edge root k) x v)).childDone u = _
        simp only [updateState, hph, childDone_afterReply]
      have hisSome_eq : (delivery (protocol edge root) (afterReply edge root k) u v).isSome =
          hasDone (delivery (protocol edge root) (afterReply edge root k) u v) := by
        rw [delivery_done_eq]
        split <;> rfl
      rw [hcd_next, hisSome_eq]
      cases hcd : (macroRun edge root k v).childDone u with
      | false => simp
      | true =>
        have hrep : (macroRun edge root k u).reported = true :=
          ((childDone_iff edge root k v u).mp hcd).2.1
        have hnone : delivery (protocol edge root) (afterReply edge root k) u v = none := by
          rw [delivery_done_eq, hrep]
          simp
        rw [hnone]
        rfl
    omega

/-- Every directed port carries at most 3 messages across the entire execution. -/
theorem edgeSends_le_three {n : Nat} (edge : Fin n → Fin n → Bool) (root u v : Fin n) (t : Nat) :
    edgeSends edge root u v t ≤ 3 := by
  have hle : edgeSends edge root u v t ≤ edgeSends edge root u v (3 * t) :=
    edgeSends_mono edge root u v (by omega)
  rw [edgeSends_boundary] at hle
  have h1 : (edge u v && spent (bfsRun edge root t u)).toNat ≤ 1 := by
    cases (edge u v && spent (bfsRun edge root t u)) <;> decide
  have h2 : (edge u v && edge v u && spent (bfsRun edge root t v)).toNat ≤ 1 := by
    cases (edge u v && edge v u && spent (bfsRun edge root t v)) <;> decide
  have h3 : ((macroRun edge root t v).childDone u).toNat ≤ 1 := by
    cases ((macroRun edge root t v).childDone u) <;> decide
  omega

/-- Each nonroot reports `.done` to at most one recipient (its unique selected BFS parent). -/
theorem report_recipient_unique {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (k : Nat) (u v₁ v₂ : Fin n)
    (h₁ : (macroRun edge root k v₁).childDone u = true)
    (h₂ : (macroRun edge root k v₂).childDone u = true) : v₁ = v₂ := by
  have hp₁ := ((childDone_iff edge root k v₁ u).mp h₁).2.2
  have hp₂ := ((childDone_iff edge root k v₂ u).mp h₂).2.2
  rw [hp₁] at hp₂
  cases hp₂
  rfl

/-- Total cumulative `Synchronous.messages` equals the sum of per-port `edgeSends`. -/
theorem messages_eq_sum_edgeSends {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat) :
    messages (protocol edge root) edge t =
      sumNat ((allPorts n).map (fun uv => edgeSends edge root uv.1 uv.2 t)) := by
  induction t with
  | zero =>
    simp [messages, edgeSends, sumNat_map_zero]
  | succ t ih =>
    rw [messages, ih]
    have hrm : roundMessages (protocol edge root) (runTerm edge root t) =
        sumNat ((allPorts n).map
          (fun uv => (delivery (protocol edge root) (runTerm edge root t) uv.1 uv.2).isSome.toNat)) :=
      occupied_eq_sumNat (allPorts n)
        (fun uv => (delivery (protocol edge root) (runTerm edge root t) uv.1 uv.2).isSome)
    change sumNat ((allPorts n).map (fun uv => edgeSends edge root uv.1 uv.2 t)) +
      roundMessages (protocol edge root) (runTerm edge root t) = _
    rw [hrm, ← sumNat_map_add]
    rfl

theorem messages_mono {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    messages (protocol edge root) edge t₁ ≤ messages (protocol edge root) edge t₂ := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [messages]
    omega

private theorem report_sum_for_sender {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) (k : Nat) (u : Fin n) :
    occupied (List.finRange n) (fun v => (macroRun edge root k v).childDone u) =
      ((macroRun edge root k u).reported).toNat := by
  cases hrep : (macroRun edge root k u).reported with
  | false =>
    apply occupied_eq_zero
    intro v _
    cases hcd : (macroRun edge root k v).childDone u with
    | false => rfl
    | true =>
      have hr := ((childDone_iff edge root k v u).mp hcd).2.1
      rw [hrep] at hr
      contradiction
  | true =>
    obtain ⟨j, hj, hdj, hne⟩ := (reported_iff edge root k u).mp hrep
    have hdk : (macroRun edge root k u).done = true := done_mono edge root (by omega) u hdj
    have hmark : (bfsRun edge root k u).marked = true := done_implies_marked edge root k u hdk
    have hps : (bfsRun edge root k u).parent.isSome = true :=
      (bfs_marked_parent_isSome_iff edge root k u hmark).mpr hne
    cases hpar : (bfsRun edge root k u).parent with
    | none => simp [hpar] at hps
    | some p =>
      have hpu : edge p u = true := BFS.parent_edge edge root k p u hpar
      have hup : edge u p = true := hsym p u hpu
      have hcongr : occupied (List.finRange n) (fun v => (macroRun edge root k v).childDone u) =
          occupied (List.finRange n) (fun v => v == p) := by
        apply occupied_congr
        intro v _
        cases hcd : (macroRun edge root k v).childDone u with
        | true =>
          have hparv := ((childDone_iff edge root k v u).mp hcd).2.2
          rw [hpar] at hparv
          cases hparv
          simp
        | false =>
          by_cases hvp : v = p
          · subst hvp
            have hcd' : (macroRun edge root k v).childDone u = true :=
              (childDone_iff edge root k v u).mpr ⟨hup, hrep, hpar⟩
            rw [hcd] at hcd'
            contradiction
          · exact (beq_eq_false_iff_ne.mpr hvp).symm
      rw [hcongr, occupied_finRange_beq p]
      rfl

/-- Exact cumulative message count at every logical boundary `3 * k` on a symmetric graph. -/
theorem messages_boundary_symm {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) (k : Nat) :
    messages (protocol edge root) edge (3 * k) =
      2 * BFS.edgesFrom edge (fun u => spent (bfsRun edge root k u)) +
      occupied (List.finRange n) (fun u => (macroRun edge root k u).reported) := by
  rw [messages_eq_sum_edgeSends]
  have hcongr := sumNat_map_congr (allPorts n)
    (fun uv => edgeSends edge root uv.1 uv.2 (3 * k))
    (fun uv =>
      ((edge uv.1 uv.2 && spent (bfsRun edge root k uv.1)).toNat +
       (edge uv.1 uv.2 && edge uv.2 uv.1 && spent (bfsRun edge root k uv.2)).toNat) +
      ((macroRun edge root k uv.2).childDone uv.1).toNat)
    (fun uv _ => edgeSends_boundary edge root uv.1 uv.2 k)
  rw [hcongr, sumNat_map_add, sumNat_map_add]
  have hsearch : sumNat ((allPorts n).map
      (fun uv => (edge uv.1 uv.2 && spent (bfsRun edge root k uv.1)).toNat)) =
      BFS.edgesFrom edge (fun u => spent (bfsRun edge root k u)) :=
    (occupied_eq_sumNat (allPorts n) (fun uv => edge uv.1 uv.2 && spent (bfsRun edge root k uv.1))).symm
  have hreply : sumNat ((allPorts n).map
      (fun uv => (edge uv.1 uv.2 && edge uv.2 uv.1 && spent (bfsRun edge root k uv.2)).toNat)) =
      BFS.edgesFrom edge (fun u => spent (bfsRun edge root k u)) := by
    have hsym_eq : sumNat ((allPorts n).map
        (fun uv => (edge uv.1 uv.2 && edge uv.2 uv.1 && spent (bfsRun edge root k uv.2)).toNat)) =
        sumNat ((allPorts n).map
        (fun uv => (edge uv.2 uv.1 && spent (bfsRun edge root k uv.2)).toNat)) := by
      apply sumNat_map_congr
      rintro ⟨u, v⟩ _
      rw [hsym.eq u v]
      cases edge v u <;> rfl
    rw [hsym_eq, sumNat_allPorts_swap (fun u v => (edge u v && spent (bfsRun edge root k u)).toNat)]
    exact hsearch
  have hreport : sumNat ((allPorts n).map
      (fun uv => ((macroRun edge root k uv.2).childDone uv.1).toNat)) =
      occupied (List.finRange n) (fun u => (macroRun edge root k u).reported) := by
    rw [sumNat_allPorts (fun u v => ((macroRun edge root k v).childDone u).toNat)]
    rw [occupied_eq_sumNat]
    apply sumNat_map_congr
    intro u _
    rw [← occupied_eq_sumNat]
    exact report_sum_for_sender edge root hsym k u
  rw [hsearch, hreply, hreport]
  omega

/-- Number of reachable nonroot vertices (same `occupied`/`List.finRange` convention as
`BFS.reachableEdges`). -/
noncomputable def reachableNonroots {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) : Nat := by
  classical
  exact occupied (List.finRange n)
    (fun v => decide (v ≠ root ∧ ∃ k, Walk edge (fun x => x == root) k v))

theorem messages_boundary_eq_total {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (k : Nat) (hk : 2 * D + 1 ≤ k) :
    messages (protocol edge root) edge (3 * k) =
      2 * BFS.reachableEdges edge root + reachableNonroots edge root := by
  classical
  rw [messages_boundary_symm edge root hsym k]
  have hedges : BFS.edgesFrom edge (fun u => spent (bfsRun edge root k u)) =
      BFS.reachableEdges edge root := by
    unfold BFS.reachableEdges BFS.edgesFrom
    apply occupied_congr
    rintro ⟨u, v⟩ _
    have heqv : spent (bfsRun edge root k u) = true ↔
        ∃ j, Walk edge (fun x => x == root) j u := by
      constructor
      · intro hsp
        have hm := bfs_spent_marked hsp
        exact ⟨k, (BFS.marked_iff_walk edge root k u).mp hm⟩
      · intro hreach
        have hwD : Walk edge (fun x => x == root) D u := hcov u hreach
        have hmD : (bfsRun edge root D u).marked = true :=
          (BFS.marked_iff_walk edge root D u).mpr hwD
        obtain ⟨d, hdle, hdist, _⟩ := BFS.marked_parent_chain edge root u D hmD
        have hact : (bfsRun edge root d u).active = true :=
          (bfs_active_iff_atDistance edge root d u).mpr hdist
        exact (bfs_spent_iff_exists_active edge root k u).mpr ⟨d, by omega, hact⟩
    cases hsp : spent (bfsRun edge root k u) with
    | true => simp [hsp, decide_eq_true (heqv.mp hsp)]
    | false =>
      have hnot : ¬ ∃ j, Walk edge (fun x => x == root) j u := by
        intro h; have := heqv.mpr h; rw [hsp] at this; contradiction
      simp [hsp, decide_eq_false hnot]
  have hnonroots : occupied (List.finRange n) (fun u => (macroRun edge root k u).reported) =
      reachableNonroots edge root := by
    unfold reachableNonroots
    apply occupied_congr
    intro u _
    have heqv : (macroRun edge root k u).reported = true ↔
        (u ≠ root ∧ ∃ j, Walk edge (fun x => x == root) j u) := by
      constructor
      · intro hrep
        obtain ⟨j, _, hdj, hne⟩ := (reported_iff edge root k u).mp hrep
        have hm := done_implies_marked edge root j u hdj
        exact ⟨hne, j, (BFS.marked_iff_walk edge root j u).mp hm⟩
      · rintro ⟨hne, hreach⟩
        have hwD : Walk edge (fun x => x == root) D u := hcov u hreach
        have hmD : (bfsRun edge root D u).marked = true :=
          (BFS.marked_iff_walk edge root D u).mpr hwD
        obtain ⟨d, hdle, hdist, _⟩ := BFS.marked_parent_chain edge root u D hmD
        have hd_pos : 1 ≤ d := by
          cases d with
          | zero =>
            cases hdist.1 with
            | seed _ hs =>
              have hr : u = root := by simpa using hs
              exact False.elim (hne hr)
          | succ _ => omega
        have hdist' : BFS.AtDistance edge root u (D - (D - d)) := by
          have : D - (D - d) = d := by omega
          simpa [this] using hdist
        have hdone : (macroRun edge root (D + (D - d) + 1) u).done = true :=
          done_by_reverse_depth edge root D hsym hcov (D - d) (by omega) u hdist'
        exact (reported_iff edge root k u).mpr ⟨D + (D - d) + 1, by omega, hdone, hne⟩
    cases hrep : (macroRun edge root k u).reported with
    | true => exact (decide_eq_true (heqv.mp hrep)).symm
    | false =>
      have hnot : ¬ (u ≠ root ∧ ∃ j, Walk edge (fun x => x == root) j u) := by
        intro h; have := heqv.mpr h; rw [hrep] at this; contradiction
      exact (decide_eq_false hnot).symm
  rw [hedges, hnonroots]

/-- Exact eventual message complexity for every physical round `t ≥ 3 * (2 * D + 1)`. -/
theorem messages_eq_after_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) :
    messages (protocol edge root) edge t =
      2 * BFS.reachableEdges edge root + reachableNonroots edge root := by
  have hlo : messages (protocol edge root) edge (3 * (2 * D + 1)) ≤
      messages (protocol edge root) edge t :=
    messages_mono edge root ht
  have hhi : messages (protocol edge root) edge t ≤
      messages (protocol edge root) edge (3 * (t + 2 * D + 1)) :=
    messages_mono edge root (by omega)
  rw [messages_boundary_eq_total edge root D hsym hcov (2 * D + 1) (Nat.le_refl _)] at hlo
  rw [messages_boundary_eq_total edge root D hsym hcov (t + 2 * D + 1) (by omega)] at hhi
  omega

/-- Complete network silence (zero messages per round) for all `t ≥ 3 * (2 * D + 1)`. -/
theorem quiet_after_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) :
    roundMessages (protocol edge root) (runTerm edge root t) = 0 := by
  have h1 := messages_eq_after_bound edge root D hsym hcov t ht
  have h2 := messages_eq_after_bound edge root D hsym hcov (t + 1) (by omega)
  rw [messages, h1] at h2
  change roundMessages (protocol edge root) (run (protocol edge root) edge t) = 0
  omega

/-- Every port carries `none` in every physical round `t ≥ 3 * (2 * D + 1)`. -/
theorem delivery_none_after_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (hsym : Symmetric edge) (hcov : BFS.CoversReachable edge root D)
    (t : Nat) (ht : 3 * (2 * D + 1) ≤ t) (u v : Fin n) :
    delivery (protocol edge root) (runTerm edge root t) u v = none := by
  have hq : occupied (allPorts n)
      (fun uv => (delivery (protocol edge root) (runTerm edge root t) uv.1 uv.2).isSome) = 0 :=
    quiet_after_bound edge root D hsym hcov t ht
  have hf := (occupied_eq_zero_iff (allPorts n) _).mp hq (u, v) (mem_allPorts u v)
  cases hd : delivery (protocol edge root) (runTerm edge root t) u v with
  | none => rfl
  | some m => simp [hd] at hf

/-- Cumulative traffic upper bound on any symmetric graph at every horizon `t`. -/
theorem messages_le_total {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) (t : Nat) :
    messages (protocol edge root) edge t ≤
      2 * BFS.reachableEdges edge root + reachableNonroots edge root := by
  obtain ⟨D, hcov⟩ := BFS.exists_cover edge root
  let T := max t (3 * (2 * D + 1))
  have hle := messages_mono edge root (Nat.le_max_left t (3 * (2 * D + 1)))
  rw [messages_eq_after_bound edge root D hsym hcov T (Nat.le_max_right t (3 * (2 * D + 1)))] at hle
  exact hle

/-- Explicit cumulative linear bound `2 * |E| + n` on any symmetric graph. -/
theorem messages_le_linear_bound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (hsym : Symmetric edge) (t : Nat) :
    messages (protocol edge root) edge t ≤
      2 * BFS.edgesFrom edge (fun _ => true) + n := by
  have htot := messages_le_total edge root hsym t
  have he : BFS.reachableEdges edge root ≤ BFS.edgesFrom edge (fun _ => true) := by
    classical
    unfold BFS.reachableEdges BFS.edgesFrom
    apply occupied_mono
    rintro ⟨u, v⟩ _ h
    cases he : edge u v <;> simp_all
  have hn : reachableNonroots edge root ≤ n := by
    classical
    unfold reachableNonroots
    have h := occupied_le (List.finRange n)
      (fun v => decide (v ≠ root ∧ ∃ k, Walk edge (fun x => x == root) k v))
    simpa [List.length_finRange] using h
  omega

end DistributedAlgorithms.BFSTermination
