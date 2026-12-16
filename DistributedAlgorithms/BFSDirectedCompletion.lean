import DistributedAlgorithms.BFSDirectedRegistration

namespace DistributedAlgorithms.BFSDirectedCompletion

open DistributedAlgorithms.Synchronous

/-- Per-origin status of a one-shot completion tag at a vertex.
`unknown` means no completion tag for that origin is known yet;
`active` means the tag was learned or originated in the previous step and will be forwarded once now;
`spent` means the tag has already been forwarded and persists silently. -/
inductive DoneStatus where
  | unknown
  | active
  | spent
  deriving DecidableEq, Repr

namespace DoneStatus

def isKnown : DoneStatus → Bool
  | .unknown => false
  | .active => true
  | .spent => true

def isActive : DoneStatus → Bool
  | .active => true
  | _ => false

def isSpent : DoneStatus → Bool
  | .spent => true
  | _ => false

end DoneStatus

/-- Local state extending `BFSDirectedRegistration.State` with persistent local completion
and a per-origin one-shot completion tag table. -/
structure State (n : Nat) where
  reg : BFSDirectedRegistration.State n
  done : Bool
  tags : Fin n → DoneStatus

/-- Bundled physical message sent on an outgoing edge in a round:
an optional registration message disjointly paired with active completion tags. -/
structure Message (n : Nat) where
  reg : Option (BFSDirectedRegistration.Message n)
  doneTags : Fin n → Bool

/-- Whether any completion tag at this vertex is active in the current round. -/
def hasActiveTag {n : Nat} (s : State n) : Bool :=
  (List.finRange n).any (fun w => (s.tags w).isActive)

/-- Project a bundled inbox to the registration inbox expected by `BFSDirectedRegistration.protocol`. -/
def regInbox {n : Nat} (inbox : Fin n → Option (Message n)) :
    Fin n → Option (BFSDirectedRegistration.Message n) :=
  fun u =>
    match inbox u with
    | some msg => msg.reg
    | none => none

/-- Whether any incoming bundled message carries an active completion tag for origin `w`. -/
def receivedTag {n : Nat} (inbox : Fin n → Option (Message n)) (w : Fin n) : Bool :=
  (List.finRange n).any fun u =>
    match inbox u with
    | some msg => msg.doneTags w
    | none => false

/-- Whether every locally accepted BFS child of `v` already has a known completion tag in `s`. -/
def allAcceptedChildrenDone {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (s : State n) : Bool :=
  (List.finRange n).all fun w =>
    !BFSDirectedRegistration.isAcceptedChild edge v s.reg w || (s.tags w).isKnown

/-- Previous-round local readiness predicate at vertex `v`:
all outgoing ports have received registration replies and every locally accepted
BFS child's completion tag is already known locally at `v`. -/
def readyToFinish {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (s : State n) : Bool :=
  BFSDirectedRegistration.allPortsReplied edge v s.reg &&
    allAcceptedChildrenDone edge v s

/-- Update the local completion tag status for origin `w` at vertex `v`.
An origin's own tag can only be initiated by its own nonroot local completion event
(never by echoed incoming messages); other relays forward each tag once upon first receipt. -/
def updateTag {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    (s : State n) (inbox : Fin n → Option (Message n)) (w : Fin n) : DoneStatus :=
  match s.tags w with
  | .active => .spent
  | .spent => .spent
  | .unknown =>
    if w == v then
      if v == root then .unknown
      else if !s.done && readyToFinish edge v s then .active
      else .unknown
    else
      if receivedTag inbox w then .active else .unknown

private def outgoingMessage {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (u : Fin n) (s : State n) (v : Fin n) : Option (Message n) :=
  match (BFSDirectedRegistration.protocol edge root).send u s.reg v with
  | some regMsg =>
    some { reg := some regMsg, doneTags := fun w => (s.tags w).isActive }
  | none =>
    if hasActiveTag s then
      some { reg := none, doneTags := fun w => (s.tags w).isActive }
    else
      none

/-- Synchronous directed BFS with child registration and bottom-up completion detection.
Uses only local state, local outgoing adjacency row, and actual incoming messages;
no diameter bound, distances, parent map, or reverse links are supplied. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n Unit (State n) (Message n) where
  edge := edge
  init := fun v _ =>
    { reg := (BFSDirectedRegistration.protocol edge root).init v ()
      done := false
      tags := fun _ => .unknown }
  send := fun u s v => outgoingMessage edge root u s v
  update := fun v s inbox =>
    { reg := (BFSDirectedRegistration.protocol edge root).update v s.reg (regInbox inbox)
      done := s.done || readyToFinish edge v s
      tags := fun w => updateTag edge root v s inbox w }

private theorem completion_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v : Fin n) :
    delivery (protocol edge root) s u v =
      if edge u v then outgoingMessage edge root u (s u) v else none := rfl

private theorem reg_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → BFSDirectedRegistration.State n) (u v : Fin n) :
    delivery (BFSDirectedRegistration.protocol edge root) s u v =
      if edge u v then (BFSDirectedRegistration.protocol edge root).send u (s u) v else none := rfl

private theorem run_done_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n) :
    (run (protocol edge root) (fun _ => ()) 0 v).done = false := rfl

private theorem run_done_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).done =
      ((run (protocol edge root) (fun _ => ()) t v).done ||
        readyToFinish edge v (run (protocol edge root) (fun _ => ()) t v)) := rfl

private theorem run_tag_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root v w : Fin n) :
    (run (protocol edge root) (fun _ => ()) 0 v).tags w = .unknown := rfl

private theorem step_tag {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (v w : Fin n) :
    (step (protocol edge root) s v).tags w =
      updateTag edge root v (s v) (fun x => delivery (protocol edge root) s x v) w := rfl

private theorem run_tag_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).tags w =
      updateTag edge root v (run (protocol edge root) (fun _ => ()) t v)
        (fun x => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) x v) w := rfl

private theorem all_eq_true_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem fin_eq_of_beq_true {n : Nat} {a b : Fin n} (h : (a == b) = true) :
    a = b := by
  simpa using h

private theorem fin_beq_false_of_ne {n : Nat} {a b : Fin n} (h : a ≠ b) :
    (a == b) = false := by
  cases heq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (fin_eq_of_beq_true heq))

theorem allAcceptedChildrenDone_iff {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (s : State n) :
    allAcceptedChildrenDone edge v s = true ↔
      ∀ w, BFSDirectedRegistration.isAcceptedChild edge v s.reg w = true →
        (s.tags w).isKnown = true := by
  rw [allAcceptedChildrenDone, all_eq_true_iff]
  constructor
  · intro h w hacc
    have hw := h w (List.mem_finRange w)
    simp [hacc] at hw
    exact hw
  · intro h w _
    cases hacc : BFSDirectedRegistration.isAcceptedChild edge v s.reg w
    · simp
    · simp [h w hacc]

theorem readyToFinish_iff {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (s : State n) :
    readyToFinish edge v s = true ↔
      BFSDirectedRegistration.allPortsReplied edge v s.reg = true ∧
        ∀ w, BFSDirectedRegistration.isAcceptedChild edge v s.reg w = true →
          (s.tags w).isKnown = true := by
  rw [readyToFinish, Bool.and_eq_true, allAcceptedChildrenDone_iff]

/-! ### Exact projection to `BFSDirectedRegistration` and `BFS` -/

private theorem regInbox_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v : Fin n) :
    regInbox (fun x => delivery (protocol edge root) s x v) u =
      delivery (BFSDirectedRegistration.protocol edge root) (fun x => (s x).reg) u v := by
  cases he : edge u v with
  | false => simp [regInbox, completion_delivery, reg_delivery, he]
  | true =>
    simp only [regInbox, completion_delivery, reg_delivery, he, ↓reduceIte, outgoingMessage]
    cases hreg : (BFSDirectedRegistration.protocol edge root).send u (s u).reg v with
    | none =>
      cases hact : hasActiveTag (s u) <;> simp
    | some msg =>
      rfl

/-- The registration component of the bundled completion protocol evolves identically to
`BFSDirectedRegistration.protocol`. -/
theorem run_reg_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).reg =
      run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ, round, step]
    have hinbox :
        regInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v) =
        (fun u => delivery (BFSDirectedRegistration.protocol edge root)
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v) := by
      funext u
      rw [regInbox_delivery]
      have hfn : (fun x => (run (protocol edge root) (fun _ => ()) t x).reg) =
          run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t := by
        funext x
        exact ih x
      rw [hfn]
    change (BFSDirectedRegistration.protocol edge root).update v
        (run (protocol edge root) (fun _ => ()) t v).reg
        (regInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v)) =
      (BFSDirectedRegistration.protocol edge root).update v
        (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v)
        (fun u => delivery (BFSDirectedRegistration.protocol edge root)
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v)
    rw [ih v, hinbox]

/-- The underlying BFS component of the bundled completion protocol evolves identically to
plain `BFS.protocol`. -/
theorem run_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).reg.bfs =
      run (BFS.protocol edge root) (fun _ => ()) t v := by
  rw [run_reg_eq, BFSDirectedRegistration.run_bfs_eq]

theorem allPortsReplied_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (h : BFSDirectedRegistration.allPortsReplied edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v) = true) :
    BFSDirectedRegistration.allPortsReplied edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) (t + 1) v) = true := by
  rw [BFSDirectedRegistration.allPortsReplied_iff] at h ⊢
  obtain ⟨hm, hall⟩ := h
  have hmBfs : (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true := by
    rwa [← BFSDirectedRegistration.run_bfs_eq edge root t v]
  have hmNext :
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) (t + 1) v).bfs.marked = true := by
    rw [BFSDirectedRegistration.run_bfs_eq]
    exact BFS.marked_persistent edge root v t hmBfs
  refine ⟨hmNext, fun w he => ?_⟩
  have hw := hall w he
  unfold BFSDirectedRegistration.portReply at hw ⊢
  simp only [he, hm, hmNext, Bool.and_self, ↓reduceIte] at hw ⊢
  cases hp : ((run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v).notices w).payload with
  | none => simp [hp] at hw
  | some p =>
    have hpNext := BFSDirectedRegistration.notice_payload_persistent edge root t v w p hp
    rw [hpNext]
    rfl

theorem allPortsReplied_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v : Fin n) {a b : Nat} (h : a ≤ b)
    (hdone : BFSDirectedRegistration.allPortsReplied edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) a v) = true) :
    BFSDirectedRegistration.allPortsReplied edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) b v) = true := by
  induction h with
  | refl => exact hdone
  | step _ ih => exact allPortsReplied_persistent edge root _ v ih

/-! ### Persistence, causal provenance, and readiness -/

private theorem hasActiveTag_of_tag_active {n : Nat} (s : State n) (w : Fin n)
    (h : (s.tags w).isActive = true) : hasActiveTag s = true := by
  rw [hasActiveTag, List.any_eq_true]
  exact ⟨w, List.mem_finRange w, h⟩

private theorem receivedTag_true_exists {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (v w : Fin n)
    (h : receivedTag (fun u => delivery (protocol edge root) s u v) w = true) :
    ∃ u, edge u v = true ∧ (s u).tags w = .active := by
  rw [receivedTag, List.any_eq_true] at h
  obtain ⟨u, _, hu⟩ := h
  cases he : edge u v with
  | false =>
    simp [completion_delivery, he] at hu
  | true =>
    simp only [completion_delivery, he, ↓reduceIte, outgoingMessage] at hu
    cases hreg : (BFSDirectedRegistration.protocol edge root).send u (s u).reg v with
    | some regMsg =>
      rw [hreg] at hu
      cases ht : (s u).tags w with
      | active => exact ⟨u, he, ht⟩
      | unknown => simp [ht, DoneStatus.isActive] at hu
      | spent => simp [ht, DoneStatus.isActive] at hu
    | none =>
      rw [hreg] at hu
      cases hact : hasActiveTag (s u) with
      | false => simp [hact] at hu
      | true =>
        simp only [hact, ↓reduceIte] at hu
        cases ht : (s u).tags w with
        | active => exact ⟨u, he, ht⟩
        | unknown => simp [ht, DoneStatus.isActive] at hu
        | spent => simp [ht, DoneStatus.isActive] at hu

private theorem receivedTag_of_active_edge {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v w : Fin n)
    (he : edge u v = true) (hact : (s u).tags w = .active) :
    receivedTag (fun x => delivery (protocol edge root) s x v) w = true := by
  rw [receivedTag, List.any_eq_true]
  refine ⟨u, List.mem_finRange u, ?_⟩
  have hactBool : ((s u).tags w).isActive = true := by rw [hact]; rfl
  have hhas : hasActiveTag (s u) = true := hasActiveTag_of_tag_active (s u) w hactBool
  simp only [completion_delivery, he, ↓reduceIte, outgoingMessage]
  cases hreg : (BFSDirectedRegistration.protocol edge root).send u (s u).reg v with
  | some regMsg => simp [hact, DoneStatus.isActive]
  | none => simp [hhas, hact, DoneStatus.isActive]

theorem done_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (h : (run (protocol edge root) (fun _ => ()) t v).done = true) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).done = true := by
  rw [run_done_succ, h]
  rfl

theorem done_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v : Fin n) {a b : Nat} (h : a ≤ b)
    (hdone : (run (protocol edge root) (fun _ => ()) a v).done = true) :
    (run (protocol edge root) (fun _ => ()) b v).done = true := by
  induction h with
  | refl => exact hdone
  | step _ ih => exact done_persistent edge root _ v ih

theorem tag_known_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).tags w).isKnown = true := by
  simp only [run_tag_succ, updateTag]
  cases ht : (run (protocol edge root) (fun _ => ()) t v).tags w with
  | unknown => simp [ht, DoneStatus.isKnown] at h
  | active => rfl
  | spent => rfl

theorem tag_known_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v w : Fin n) {a b : Nat} (h : a ≤ b)
    (known : ((run (protocol edge root) (fun _ => ()) a v).tags w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) b v).tags w).isKnown = true := by
  induction h with
  | refl => exact known
  | step _ ih => exact tag_known_persistent edge root _ v w ih

theorem tag_spent_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).tags w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).tags w).isSpent = true := by
  simp only [run_tag_succ, updateTag]
  cases ht : (run (protocol edge root) (fun _ => ()) t v).tags w with
  | unknown => simp [ht, DoneStatus.isSpent] at h
  | active => simp [ht, DoneStatus.isSpent] at h
  | spent => rfl

theorem tag_spent_after_known {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).tags w).isSpent = true := by
  simp only [run_tag_succ, updateTag]
  cases ht : (run (protocol edge root) (fun _ => ()) t v).tags w with
  | unknown => simp [ht, DoneStatus.isKnown] at h
  | active => rfl
  | spent => rfl

theorem tag_spent_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v w : Fin n) {a b : Nat} (h : a ≤ b)
    (hs : ((run (protocol edge root) (fun _ => ()) a v).tags w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) b v).tags w).isSpent = true := by
  induction h with
  | refl => exact hs
  | step _ ih => exact tag_spent_persistent edge root _ v w ih

/-- After one synchronous step, a vertex's completion tag for `w` is spent if and only if
it was already known at the start of the round. -/
private theorem tag_isSpent_succ_iff {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u w : Fin n) :
    ((step (protocol edge root) s u).tags w).isSpent = ((s u).tags w).isKnown := by
  simp only [step_tag, updateTag]
  cases ht : (s u).tags w with
  | active => rfl
  | spent => rfl
  | unknown =>
    dsimp only
    by_cases hwu : w = u
    · subst hwu
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hwr : w = root
      · subst hwr
        simp [DoneStatus.isSpent, DoneStatus.isKnown]
      · have hbeq : (w == root) = false := fin_beq_false_of_ne hwr
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        cases (!(s w).done && readyToFinish edge w (s w)) <;>
          simp [DoneStatus.isSpent, DoneStatus.isKnown]
    · have hbeq : (w == u) = false := fin_beq_false_of_ne hwu
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases receivedTag (fun x => delivery (protocol edge root) s x u) w <;>
        simp [DoneStatus.isSpent, DoneStatus.isKnown]

/-- The root's completion event is local only and never creates a completion tag anywhere. -/
theorem root_tag_unknown {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).tags root = .unknown := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_tag_succ, updateTag, ih v]
    by_cases hrv : root = v
    · subst hrv
      simp
    · have hbeq : (root == v) = false := fin_beq_false_of_ne hrv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases hrec : receivedTag (fun x => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) x v) root with
      | false => rfl
      | true =>
        obtain ⟨u, _, hact⟩ := receivedTag_true_exists edge root _ v root hrec
        rw [ih u] at hact
        cases hact

/-- Every nonroot vertex holds its own completion tag if and only if it is locally done. -/
theorem own_tag_iff_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) (hne : v ≠ root) :
    ((run (protocol edge root) (fun _ => ()) t v).tags v).isKnown = true ↔
      (run (protocol edge root) (fun _ => ()) t v).done = true := by
  induction t with
  | zero =>
    change false = true ↔ false = true
    exact Iff.rfl
  | succ t ih =>
    rw [run_tag_succ, run_done_succ]
    cases hdone : (run (protocol edge root) (fun _ => ()) t v).done with
    | true =>
      have hk : ((run (protocol edge root) (fun _ => ()) t v).tags v).isKnown = true :=
        ih.mpr hdone
      simp only [updateTag, Bool.true_or]
      cases ht : (run (protocol edge root) (fun _ => ()) t v).tags v with
      | unknown => simp [ht, DoneStatus.isKnown] at hk
      | active => simp [DoneStatus.isKnown]
      | spent => simp [DoneStatus.isKnown]
    | false =>
      have ht : (run (protocol edge root) (fun _ => ()) t v).tags v = .unknown := by
        cases h : (run (protocol edge root) (fun _ => ()) t v).tags v with
        | unknown => rfl
        | active =>
          have hd := ih.mp (by rw [h]; rfl)
          rw [hdone] at hd
          cases hd
        | spent =>
          have hd := ih.mp (by rw [h]; rfl)
          rw [hdone] at hd
          cases hd
      have hvr : (v == root) = false := fin_beq_false_of_ne hne
      simp only [updateTag, ht, hdone, beq_self_eq_true, ↓reduceIte, hvr, Bool.false_eq_true,
        Bool.not_false, Bool.true_and, Bool.false_or]
      cases readyToFinish edge v (run (protocol edge root) (fun _ => ()) t v) <;>
        simp [DoneStatus.isKnown]

/-- Causal provenance: whenever any vertex holds a known completion tag for origin `w`,
`w` is nonroot and `w` is already locally done at that round. -/
theorem tag_sound_origin_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true) :
    w ≠ root ∧ (run (protocol edge root) (fun _ => ()) t w).done = true := by
  induction t generalizing v with
  | zero =>
    rw [run_tag_zero] at h
    cases h
  | succ t ih =>
    rw [run_tag_succ] at h
    simp only [updateTag] at h
    cases ht : (run (protocol edge root) (fun _ => ()) t v).tags w with
    | active =>
      obtain ⟨hne, hd⟩ := ih v (by rw [ht]; rfl)
      exact ⟨hne, done_persistent edge root t w hd⟩
    | spent =>
      obtain ⟨hne, hd⟩ := ih v (by rw [ht]; rfl)
      exact ⟨hne, done_persistent edge root t w hd⟩
    | unknown =>
      rw [ht] at h
      dsimp only at h
      by_cases hwv : w = v
      · subst hwv
        simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases hwr : w = root
        · subst hwr
          simp [DoneStatus.isKnown] at h
        · have hbeq : (w == root) = false := fin_beq_false_of_ne hwr
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
          cases hcond : (!(run (protocol edge root) (fun _ => ()) t w).done &&
              readyToFinish edge w (run (protocol edge root) (fun _ => ()) t w)) with
          | false => simp [hcond, DoneStatus.isKnown] at h
          | true =>
            have hready :
                readyToFinish edge w (run (protocol edge root) (fun _ => ()) t w) = true :=
              ((Bool.and_eq_true _ _).mp hcond).2
            refine ⟨hwr, ?_⟩
            rw [run_done_succ, hready]
            simp
      · have hbeq : (w == v) = false := fin_beq_false_of_ne hwv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : receivedTag (fun x => delivery (protocol edge root)
            (run (protocol edge root) (fun _ => ()) t) x v) w with
        | false => simp [hrec, DoneStatus.isKnown] at h
        | true =>
          obtain ⟨u, _, hact⟩ := receivedTag_true_exists edge root _ v w hrec
          obtain ⟨hne, hd⟩ := ih u (by rw [hact]; rfl)
          exact ⟨hne, done_persistent edge root t w hd⟩

/-- Strictly earlier provenance for relayed tags: if `v ≠ w` holds a known completion tag
for `w` at round `t + 1`, then `w` is nonroot and was already locally done at round `t`. -/
theorem tag_sound_strict_of_ne {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) (hne : v ≠ w)
    (h : ((run (protocol edge root) (fun _ => ()) (t + 1) v).tags w).isKnown = true) :
    w ≠ root ∧ (run (protocol edge root) (fun _ => ()) t w).done = true := by
  rw [run_tag_succ] at h
  simp only [updateTag] at h
  cases ht : (run (protocol edge root) (fun _ => ()) t v).tags w with
  | active => exact tag_sound_origin_done edge root t v w (by rw [ht]; rfl)
  | spent => exact tag_sound_origin_done edge root t v w (by rw [ht]; rfl)
  | unknown =>
    rw [ht] at h
    dsimp only at h
    have hbeq : (w == v) = false := fin_beq_false_of_ne (fun heq => hne heq.symm)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    cases hrec : receivedTag (fun x => delivery (protocol edge root)
        (run (protocol edge root) (fun _ => ()) t) x v) w with
    | false => simp [hrec, DoneStatus.isKnown] at h
    | true =>
      obtain ⟨u, _, hact⟩ := receivedTag_true_exists edge root _ v w hrec
      exact tag_sound_origin_done edge root t u w (by rw [hact]; rfl)

/-- A `false → true` local completion transition requires `readyToFinish` in the previous round. -/
theorem done_transition_ready {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hprev : (run (protocol edge root) (fun _ => ()) t v).done = false)
    (hnext : (run (protocol edge root) (fun _ => ()) (t + 1) v).done = true) :
    readyToFinish edge v (run (protocol edge root) (fun _ => ()) t v) = true := by
  rw [run_done_succ, hprev] at hnext
  simpa using hnext

/-- Readiness at round `t` implies all outgoing ports replied at `t` and every actual BFS child
at any round `t' ≥ t` is nonroot and already done at round `t`. -/
theorem readyToFinish_children_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hready : readyToFinish edge v (run (protocol edge root) (fun _ => ()) t v) = true) :
    BFSDirectedRegistration.allPortsReplied edge v
      (run (protocol edge root) (fun _ => ()) t v).reg = true ∧
    ∀ t', t ≤ t' → ∀ w,
      (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v →
      w ≠ root ∧ (run (protocol edge root) (fun _ => ()) t w).done = true := by
  rw [readyToFinish_iff] at hready
  obtain ⟨hports, hchildren⟩ := hready
  refine ⟨hports, fun t' hle w hpar => ?_⟩
  have hportsReg : BFSDirectedRegistration.allPortsReplied edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v) = true := by
    rwa [← run_reg_eq edge root t v]
  have haccReg : BFSDirectedRegistration.isAcceptedChild edge v
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t v) w = true :=
    (BFSDirectedRegistration.children_exact_of_allPortsReplied edge root t v
      hportsReg t' hle w).mpr hpar
  have hacc : BFSDirectedRegistration.isAcceptedChild edge v
      (run (protocol edge root) (fun _ => ()) t v).reg w = true := by
    rwa [run_reg_eq edge root t v]
  exact tag_sound_origin_done edge root t v w (hchildren w hacc)

/-- Every done vertex has an earlier firing transition `t₀ → t₀ + 1` at which `readyToFinish` held. -/
theorem done_firing_round {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hdone : (run (protocol edge root) (fun _ => ()) t v).done = true) :
    ∃ t₀ < t,
      (run (protocol edge root) (fun _ => ()) t₀ v).done = false ∧
      (run (protocol edge root) (fun _ => ()) (t₀ + 1) v).done = true ∧
      readyToFinish edge v (run (protocol edge root) (fun _ => ()) t₀ v) = true := by
  induction t with
  | zero => rw [run_done_zero] at hdone; cases hdone
  | succ t ih =>
    cases hprev : (run (protocol edge root) (fun _ => ()) t v).done with
    | true =>
      obtain ⟨t₀, hlt, hf, ht1, hready⟩ := ih hprev
      exact ⟨t₀, by omega, hf, ht1, hready⟩
    | false =>
      exact ⟨t, by omega, hprev, hdone, done_transition_ready edge root t v hprev hdone⟩

/-- Readiness of any done vertex: all outgoing ports have replied at its firing round `t₀ < t`
and persistently at `t`, and every actual BFS child at any round `t' ≥ t₀` was already done at `t₀`. -/
theorem done_ready {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hdone : (run (protocol edge root) (fun _ => ()) t v).done = true) :
    BFSDirectedRegistration.allPortsReplied edge v
      (run (protocol edge root) (fun _ => ()) t v).reg = true ∧
    ∃ t₀ < t,
      BFSDirectedRegistration.allPortsReplied edge v
        (run (protocol edge root) (fun _ => ()) t₀ v).reg = true ∧
      ∀ t', t₀ ≤ t' → ∀ w,
        (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v →
        w ≠ root ∧ (run (protocol edge root) (fun _ => ()) t₀ w).done = true := by
  obtain ⟨t₀, hlt, _, _, hready⟩ := done_firing_round edge root t v hdone
  obtain ⟨hports0, hchildren0⟩ := readyToFinish_children_done edge root t₀ v hready
  have hportsT : BFSDirectedRegistration.allPortsReplied edge v
      (run (protocol edge root) (fun _ => ()) t v).reg = true := by
    rw [run_reg_eq]
    apply allPortsReplied_later edge root v (show t₀ ≤ t by omega)
    rwa [← run_reg_eq edge root t₀ v]
  exact ⟨hportsT, t₀, hlt, hports0, hchildren0⟩

/-- Strict timing for arbitrary already-done rounds: if `v` is done at `t`, then `t ≥ 1` and
every actual BFS child of `v` (at any `t' ≥ t`) is nonroot and was already done by round `t - 1`. -/
theorem done_children_done_strict {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hdone : (run (protocol edge root) (fun _ => ()) t v).done = true) :
    1 ≤ t ∧
    ∀ t', t ≤ t' → ∀ w,
      (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v →
      w ≠ root ∧
        (run (protocol edge root) (fun _ => ()) (t - 1) w).done = true ∧
        (run (protocol edge root) (fun _ => ()) t w).done = true := by
  obtain ⟨_, t₀, hlt, _, hchildren⟩ := done_ready edge root t v hdone
  refine ⟨by omega, fun t' hle w hpar => ?_⟩
  obtain ⟨hne, hd0⟩ := hchildren t' (by omega) w hpar
  exact ⟨hne,
    done_later edge root w (by omega) hd0,
    done_later edge root w (by omega) hd0⟩

/-! ### Safety: root done implies all reachable vertices done (no diameter assumed) -/

theorem done_child_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (p v : Fin n)
    (hp : (run (protocol edge root) (fun _ => ()) t p).done = true)
    (hpar : (run (BFS.protocol edge root) (fun _ => ()) t v).parent = some p) :
    (run (protocol edge root) (fun _ => ()) t v).done = true :=
  ((done_children_done_strict edge root t p hp).2 t (Nat.le_refl t) v hpar).2.2

/-- Downward closure along the stored BFS parent chain at a fixed observation round. -/
theorem done_of_parentChain {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t d : Nat) (v : Fin n)
    (hroot : (run (protocol edge root) (fun _ => ()) t root).done = true)
    (hchain : BFS.ParentChain edge root
      (run (BFS.protocol edge root) (fun _ => ()) t) v d) :
    (run (protocol edge root) (fun _ => ()) t v).done = true := by
  induction hchain with
  | root => exact hroot
  | child hpar _ _ ih => exact done_child_done edge root t _ _ ih hpar

/-- If the root is done at round `t`, every BFS-marked vertex at `t` is already done at `t`. -/
theorem done_of_marked_of_root_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hroot : (run (protocol edge root) (fun _ => ()) t root).done = true)
    (hmark : (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true) :
    (run (protocol edge root) (fun _ => ()) t v).done = true := by
  obtain ⟨d, _, _, hchain⟩ := BFS.marked_parent_chain edge root v t hmark
  exact done_of_parentChain edge root t d v hroot hchain

/-- Every outgoing neighbor of a done vertex is already marked in plain BFS at the same round. -/
theorem marked_edge_of_done {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v : Fin n)
    (hdone : (run (protocol edge root) (fun _ => ()) t u).done = true)
    (he : edge u v = true) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true := by
  have hports : BFSDirectedRegistration.allPortsReplied edge u
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t u) = true := by
    rw [← run_reg_eq edge root t u]
    exact (done_ready edge root t u hdone).1
  have hsome := ((BFSDirectedRegistration.allPortsReplied_iff edge u _).mp hports).2 v he
  cases hr : BFSDirectedRegistration.portReply edge u
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t u) v with
  | none => rw [hr] at hsome; cases hsome
  | some r => exact (BFSDirectedRegistration.reply_sound edge root t u v r hr).2.1

/-- Safety without any diameter assumption: if the root is locally done at round `t`,
then every vertex reachable from the root is already marked in plain BFS and locally done at `t`. -/
theorem root_done_implies_all_reachable_done {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat)
    (hroot : (run (protocol edge root) (fun _ => ()) t root).done = true)
    (v : Fin n) (k : Nat) (hwalk : Walk edge (fun x => x == root) k v) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true ∧
      (run (protocol edge root) (fun _ => ()) t v).done = true := by
  induction hwalk with
  | seed u hu =>
    have hur : u = root := fin_eq_of_beq_true hu
    subst u
    exact ⟨BFS.root_marked edge _ t, hroot⟩
  | wait _ ih => exact ih
  | hop _ he ih =>
    have hmark := marked_edge_of_done edge root t _ _ ih.2 he
    exact ⟨hmark, done_of_marked_of_root_done edge root t _ hroot hmark⟩

theorem root_done_implies_reachable_done {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat)
    (hroot : (run (protocol edge root) (fun _ => ()) t root).done = true)
    (v : Fin n) (hreach : ∃ k, Walk edge (fun x => x == root) k v) :
    (run (protocol edge root) (fun _ => ()) t v).done = true := by
  obtain ⟨k, hwalk⟩ := hreach
  exact (root_done_implies_all_reachable_done edge root t hroot v k hwalk).2

/-! ### Tag propagation and quadratic-diameter liveness -/

/-- Propagation invariant: once a relay's completion tag for origin `w` is spent,
every outgoing neighbor already holds a known completion tag for `w`. -/
theorem spent_neighbor_known {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v w : Fin n)
    (he : edge u v = true)
    (hspent : ((run (protocol edge root) (fun _ => ()) t u).tags w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true := by
  induction t with
  | zero =>
    rw [run_tag_zero] at hspent
    cases hspent
  | succ t ih =>
    simp only [run_succ, round, tag_isSpent_succ_iff] at hspent
    cases hu : (run (protocol edge root) (fun _ => ()) t u).tags w with
    | unknown => simp [hu, DoneStatus.isKnown] at hspent
    | spent =>
      exact tag_known_persistent edge root t v w (ih (by rw [hu]; rfl))
    | active =>
      have hrec : receivedTag (fun x => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) x v) w = true :=
        receivedTag_of_active_edge edge root (run (protocol edge root) (fun _ => ()) t) u v w he hu
      rw [run_tag_succ]
      simp only [updateTag]
      cases hv : (run (protocol edge root) (fun _ => ()) t v).tags w with
      | active => rfl
      | spent => rfl
      | unknown =>
        dsimp only
        by_cases hwv : w = v
        · subst hwv
          obtain ⟨hne, hdone⟩ := tag_sound_origin_done edge root t u w (by rw [hu]; rfl)
          have hown : ((run (protocol edge root) (fun _ => ()) t w).tags w).isKnown = true :=
            (own_tag_iff_done edge root t w hne).mpr hdone
          rw [hv] at hown
          cases hown
        · have hbeq : (w == v) = false := fin_beq_false_of_ne hwv
          simp [hbeq, hrec, DoneStatus.isKnown]

/-- One-hop completion tag propagation, even when the tag is already spent at `u`. -/
theorem tag_edge_next {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v w : Fin n)
    (hu : ((run (protocol edge root) (fun _ => ()) t u).tags w).isKnown = true)
    (he : edge u v = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).tags w).isKnown = true := by
  have hspent : ((run (protocol edge root) (fun _ => ()) (t + 1) u).tags w).isSpent = true :=
    tag_spent_after_known edge root t u w hu
  exact spent_neighbor_known edge root (t + 1) u v w he hspent

/-- Multi-hop completion tag propagation along any bounded directed walk `Walk`. -/
theorem tag_of_walk {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t₀ k : Nat) (s v w : Fin n)
    (hstart : ((run (protocol edge root) (fun _ => ()) t₀ s).tags w).isKnown = true)
    (hwalk : Walk edge (fun x => x == s) k v) :
    ((run (protocol edge root) (fun _ => ()) (t₀ + k) v).tags w).isKnown = true := by
  induction hwalk with
  | seed u hu =>
    have hus : u = s := fin_eq_of_beq_true hu
    simpa [hus] using hstart
  | wait _ ih =>
    exact tag_known_persistent edge root _ _ w ih
  | hop _ he ih =>
    exact tag_edge_next edge root _ _ _ w ih he

/-- Under external diameter bound `D`, once a nonroot vertex `w` is locally done at `t₀`,
its completion tag is known at every vertex by round `t₀ + D` and persistently thereafter. -/
theorem nonroot_done_tag_everywhere {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t₀ t : Nat) (w v : Fin n)
    (diam : BFSDirectedRegistration.DiameterBound edge D)
    (hne : w ≠ root)
    (hdone : (run (protocol edge root) (fun _ => ()) t₀ w).done = true)
    (late : t₀ + D ≤ t) :
    ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true := by
  have hown : ((run (protocol edge root) (fun _ => ()) t₀ w).tags w).isKnown = true :=
    (own_tag_iff_done edge root t₀ w hne).mpr hdone
  have hprop : ((run (protocol edge root) (fun _ => ()) (t₀ + D) v).tags w).isKnown = true :=
    tag_of_walk edge root t₀ D w v w hown (diam w v)
  exact tag_known_later edge root v w late hprop

private theorem atDistance_unique {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) {d₁ d₂ : Nat}
    (h₁ : BFS.AtDistance edge root v d₁) (h₂ : BFS.AtDistance edge root v d₂) :
    d₁ = d₂ := by
  by_cases hlt : d₁ < d₂
  · exact False.elim (h₂.2 d₁ hlt h₁.1)
  · by_cases hgt : d₂ < d₁
    · exact False.elim (h₁.2 d₂ hgt h₂.1)
    · omega

private theorem exists_atDistance_le {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D) (v : Fin n) :
    ∃ d ≤ D, BFS.AtDistance edge root v d := by
  have hmark : (run (BFS.protocol edge root) (fun _ => ()) D v).marked = true :=
    (BFS.marked_iff_walk edge root D v).mpr (diam root v)
  obtain ⟨d, hle, hdist, _⟩ := BFS.marked_parent_chain edge root v D hmark
  exact ⟨d, hle, hdist⟩

private theorem child_atDistance_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t d : Nat) (v w : Fin n)
    (diam : BFSDirectedRegistration.DiameterBound edge D)
    (hle : D ≤ t)
    (hv : BFS.AtDistance edge root v d)
    (hpar : (run (BFS.protocol edge root) (fun _ => ()) t w).parent = some v) :
    w ≠ root ∧ BFS.AtDistance edge root w (d + 1) := by
  have hne : w ≠ root := by
    intro hwr
    rw [hwr, BFS.root_parent edge root t] at hpar
    cases hpar
  obtain ⟨dw, hdw_le, hdw⟩ := exists_atDistance_le edge root D diam w
  cases dw with
  | zero =>
    cases hdw.1 with
    | seed _ hs => exact False.elim (hne (fin_eq_of_beq_true hs))
  | succ d' =>
    obtain ⟨u, hpar_disc, _, _, hu_dist⟩ := BFS.parent_at_discovery edge root w d' hdw
    have hmark : (run (BFS.protocol edge root) (fun _ => ()) (d' + 1) w).marked = true :=
      (BFS.marked_iff_walk edge root (d' + 1) w).mpr hdw.1
    have hstable := BFS.parent_stable edge root w (show d' + 1 ≤ t by omega) hmark
    rw [hpar_disc] at hstable
    rw [hpar] at hstable
    have huv : v = u := by simpa using hstable
    subst huv
    have hdd : d = d' := atDistance_unique edge root v hv hu_dist
    subst hdd
    exact ⟨hne, hdw⟩

/-- Level-by-level completion bound for remaining distance `k` below maximum depth `D`. -/
def levelDeadline (D k : Nat) : Nat :=
  2 * D + 1 + k * (D + 1)

/-- Concrete quadratic diameter bound `2 * D + (D + 1) * (D + 1)` by which every vertex is done
and every nonroot completion tag is known everywhere. -/
def completionDeadline (D : Nat) : Nat :=
  2 * D + (D + 1) * (D + 1)

theorem levelDeadline_succ (D k : Nat) :
    levelDeadline D k + D + 1 = levelDeadline D (k + 1) := by
  unfold levelDeadline
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem levelDeadline_top_add_D (D : Nat) :
    levelDeadline D D + D = completionDeadline D := by
  unfold levelDeadline completionDeadline
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem levelDeadline_top_le_completion (D : Nat) :
    levelDeadline D D ≤ completionDeadline D := by
  have h := levelDeadline_top_add_D D
  omega

/-- Bottom-up induction on remaining depth `D - d`: every vertex at shortest BFS distance `d`
with `D - d ≤ k` is locally done by round `levelDeadline D k`. -/
theorem done_by_levelDeadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D) :
    ∀ k, ∀ v d, BFS.AtDistance edge root v d → D - d ≤ k →
      (run (protocol edge root) (fun _ => ()) (levelDeadline D k) v).done = true := by
  intro k
  induction k with
  | zero =>
    intro v d hv hrem
    obtain ⟨dv, hdv_le, hdv⟩ := exists_atDistance_le edge root D diam v
    have hdd : d = dv := atDistance_unique edge root v hv hdv
    have hdD : d = D := by omega
    rw [hdD] at hv
    have hready :
        readyToFinish edge v (run (protocol edge root) (fun _ => ()) (2 * D) v) = true := by
      rw [readyToFinish_iff]
      have hportsReg : BFSDirectedRegistration.allPortsReplied edge v
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) (2 * D) v) = true :=
        BFSDirectedRegistration.allPortsReplied_by_deadline edge root D (2 * D) diam
          (Nat.le_refl _) v
      refine ⟨by rw [run_reg_eq]; exact hportsReg, fun w hacc => ?_⟩
      rw [run_reg_eq] at hacc
      have hpar : (run (BFS.protocol edge root) (fun _ => ()) (2 * D) w).parent = some v :=
        (BFSDirectedRegistration.children_exact_of_allPortsReplied edge root (2 * D) v
          hportsReg (2 * D) (Nat.le_refl _) w).mp hacc
      have hw_dist : BFS.AtDistance edge root w (D + 1) :=
        (child_atDistance_succ edge root D (2 * D) D v w diam (by omega) hv hpar).2
      obtain ⟨dw, hdw_le, hdw⟩ := exists_atDistance_le edge root D diam w
      have heq : D + 1 = dw := atDistance_unique edge root w hw_dist hdw
      omega
    have hstep : (run (protocol edge root) (fun _ => ()) (2 * D + 1) v).done = true := by
      rw [run_done_succ, hready]
      simp
    simpa [levelDeadline] using hstep
  | succ k ih =>
    intro v d hv hrem
    let t₁ := levelDeadline D k + D
    have h2D : 2 * D ≤ t₁ := by
      dsimp only [t₁, levelDeadline]
      omega
    have hready :
        readyToFinish edge v (run (protocol edge root) (fun _ => ()) t₁ v) = true := by
      rw [readyToFinish_iff]
      have hportsReg : BFSDirectedRegistration.allPortsReplied edge v
          (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t₁ v) = true :=
        BFSDirectedRegistration.allPortsReplied_by_deadline edge root D t₁ diam h2D v
      refine ⟨by rw [run_reg_eq]; exact hportsReg, fun w hacc => ?_⟩
      rw [run_reg_eq] at hacc
      have hpar : (run (BFS.protocol edge root) (fun _ => ()) t₁ w).parent = some v :=
        (BFSDirectedRegistration.children_exact_of_allPortsReplied edge root t₁ v
          hportsReg t₁ (Nat.le_refl _) w).mp hacc
      obtain ⟨hw_ne, hw_dist⟩ :=
        child_atDistance_succ edge root D t₁ d v w diam (by omega) hv hpar
      have hw_done :
          (run (protocol edge root) (fun _ => ()) (levelDeadline D k) w).done = true :=
        ih w (d + 1) hw_dist (by omega)
      exact nonroot_done_tag_everywhere edge root D (levelDeadline D k) t₁ w v
        diam hw_ne hw_done (Nat.le_refl _)
    have hstep : (run (protocol edge root) (fun _ => ()) (t₁ + 1) v).done = true := by
      rw [run_done_succ, hready]
      simp
    have htime : t₁ + 1 = levelDeadline D (k + 1) := levelDeadline_succ D k
    rwa [htime] at hstep

/-- Every vertex is locally done by `levelDeadline D D = 2 * D + 1 + D * (D + 1)`. -/
theorem all_done_by_levelDeadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : levelDeadline D D ≤ t) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).done = true := by
  obtain ⟨d, hle, hdist⟩ := exists_atDistance_le edge root D diam v
  have hdone := done_by_levelDeadline edge root D diam D v d hdist (by omega)
  exact done_later edge root v late hdone

/-- Under external diameter bound `D`, every vertex (including the root, even on graphs with
self-loops and on singleton `D = 0`) is locally done by `2 * D + (D + 1) * (D + 1)`. -/
theorem all_done_by_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D ≤ t) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).done = true := by
  have hle : levelDeadline D D ≤ t :=
    Nat.le_trans (levelDeadline_top_le_completion D) late
  exact all_done_by_levelDeadline edge root D t diam hle v

/-- Under external diameter bound `D`, every nonroot completion tag is known at every vertex
by `completionDeadline D = 2 * D + (D + 1) * (D + 1)`. -/
theorem nonroot_tag_known_by_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D ≤ t) (v w : Fin n) (hne : w ≠ root) :
    ((run (protocol edge root) (fun _ => ()) t v).tags w).isKnown = true := by
  have hdone :
      (run (protocol edge root) (fun _ => ()) (levelDeadline D D) w).done = true :=
    all_done_by_levelDeadline edge root D (levelDeadline D D) diam (Nat.le_refl _) w
  have hle : levelDeadline D D + D ≤ t := by
    rw [levelDeadline_top_add_D]
    exact late
  exact nonroot_done_tag_everywhere edge root D (levelDeadline D D) t w v diam hne hdone hle

/-! ### Quiet suffix, physical bundled traffic bounds, and one-send-per-edge completion tags -/

private theorem occupied_mono {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x, f x = true → g x = true) :
    occupied xs f ≤ occupied xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x
    cases hf : f x <;> cases hg : g x <;> simp_all [occupied] <;> omega

private theorem occupied_split {α : Type} (xs : List α) (a b c : α → Bool)
    (h : ∀ x, (a x).toNat + (b x).toNat = (c x).toNat) :
    occupied xs a + occupied xs b = occupied xs c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x
    cases ha : a x <;> cases hb : b x <;> cases hc : c x <;>
      simp_all [occupied] <;> omega

private theorem occupied_zero {α : Type} (xs : List α) (f : α → Bool)
    (h : ∀ x, f x = false) :
    occupied xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [occupied, h x] using ih

private theorem occupied_eq_zero_of_mem {α : Type} (xs : List α) (f : α → Bool)
    (hzero : occupied xs f = 0) : ∀ x ∈ xs, f x = false := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx
    cases hfa : f a with
    | true =>
      simp [occupied, hfa] at hzero
    | false =>
      have hzero' : occupied as f = 0 := by simpa [occupied, hfa] using hzero
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hfa
      · exact ih hzero' x hmem

private theorem mem_edgePairs {n : Nat} (u v : Fin n) :
    (u, v) ∈ (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, y))) := by
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_finRange u, ?_⟩
  rw [List.mem_map]
  exact ⟨v, List.mem_finRange v, rfl⟩

/-- At round `completionDeadline D + 1` and thereafter, no vertex has an active completion tag. -/
theorem hasActiveTag_false_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D + 1 ≤ t) (v : Fin n) :
    hasActiveTag (run (protocol edge root) (fun _ => ()) t v) = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hk : completionDeadline D ≤ k := by omega
  apply Bool.eq_false_iff.mpr
  intro hact
  rw [hasActiveTag, List.any_eq_true] at hact
  obtain ⟨w, _, hw⟩ := hact
  by_cases hwr : w = root
  · subst hwr
    rw [root_tag_unknown] at hw
    cases hw
  · have hknown : ((run (protocol edge root) (fun _ => ()) k v).tags w).isKnown = true :=
      nonroot_tag_known_by_deadline edge root D k diam hk v w hwr
    have hspent : ((run (protocol edge root) (fun _ => ()) (k + 1) v).tags w).isSpent = true :=
      tag_spent_after_known edge root k v w hknown
    cases ht : (run (protocol edge root) (fun _ => ()) (k + 1) v).tags w <;>
      simp only [ht, DoneStatus.isSpent, DoneStatus.isActive, Bool.false_eq_true] at hspent hw ⊢

private theorem reg_delivery_none_after_deadline {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : 2 * D + 1 ≤ t) (u v : Fin n) :
    delivery (BFSDirectedRegistration.protocol edge root)
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v = none := by
  have hzero := BFSDirectedRegistration.quiet_after_deadline edge root D t diam late
  unfold roundMessages at hzero
  have hfalse := occupied_eq_zero_of_mem _ _ hzero (u, v) (mem_edgePairs u v)
  cases hdel : delivery (BFSDirectedRegistration.protocol edge root)
      (run (BFSDirectedRegistration.protocol edge root) (fun _ => ()) t) u v with
  | none => rfl
  | some msg => simp [hdel] at hfalse

/-- Every physical link carries no bundled message at round `completionDeadline D + 1` or later. -/
theorem delivery_none_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D + 1 ≤ t) (u v : Fin n) :
    delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v = none := by
  have hregLate : 2 * D + 1 ≤ t := by
    unfold completionDeadline at late
    omega
  cases he : edge u v with
  | false => simp [completion_delivery, he]
  | true =>
    have hregNone := reg_delivery_none_after_deadline edge root D t diam hregLate u v
    simp only [reg_delivery, he, ↓reduceIte] at hregNone
    have hsendNone : (BFSDirectedRegistration.protocol edge root).send u
        (run (protocol edge root) (fun _ => ()) t u).reg v = none := by
      rw [run_reg_eq]
      exact hregNone
    have htagFalse := hasActiveTag_false_after_deadline edge root D t diam late u
    simp [completion_delivery, he, outgoingMessage, hsendNone, htagFalse]

/-- Quiet suffix: every round at or after `completionDeadline D + 1` sends zero physical messages. -/
theorem quiet_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D + 1 ≤ t) :
    roundMessages (protocol edge root) (run (protocol edge root) (fun _ => ()) t) = 0 := by
  unfold roundMessages
  apply occupied_zero
  rintro ⟨u, v⟩
  dsimp only
  rw [delivery_none_after_deadline edge root D t diam late u v]
  rfl

/-- Every round sends at most one bundled physical message per present directed edge. -/
theorem roundMessages_le_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) :
    roundMessages (protocol edge root) s ≤ BFS.edgesFrom edge (fun _ => true) := by
  unfold roundMessages BFS.edgesFrom
  apply occupied_mono
  rintro ⟨u, v⟩ h
  dsimp only at h ⊢
  cases he : edge u v
  · simp [completion_delivery, he] at h
  · simp

/-- In any `t`-round prefix, cumulative physical bundled sends are at most `t` times the edge count. -/
theorem messages_le_rounds_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) :
    messages (protocol edge root) (fun _ => ()) t ≤
      t * BFS.edgesFrom edge (fun _ => true) := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    rw [messages, Nat.succ_mul]
    exact Nat.add_le_add ih (roundMessages_le_edges edge root _)

/-- Cumulative physical bundled message traffic freezes at round `completionDeadline D + 1`. -/
theorem messages_eq_at_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D + 1 ≤ t) :
    messages (protocol edge root) (fun _ => ()) t =
      messages (protocol edge root) (fun _ => ()) (completionDeadline D + 1) := by
  induction late with
  | refl => rfl
  | step hm ih =>
    rw [messages, ih, quiet_after_deadline edge root D _ diam hm, Nat.add_zero]

/-- For every finite prefix, cumulative physical bundled sends are bounded by
`(completionDeadline D + 1)` times the number of present directed edges. -/
theorem messages_le_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D) :
    messages (protocol edge root) (fun _ => ()) t ≤
      (completionDeadline D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases hle : t ≤ completionDeadline D + 1
  · exact Nat.le_trans (messages_le_rounds_edges edge root t)
      (Nat.mul_le_mul_right _ hle)
  · rw [messages_eq_at_deadline edge root D t diam (by omega)]
    exact messages_le_rounds_edges edge root (completionDeadline D + 1)

/-- Whether a bundled delivery on `(u, v)` carries an active completion tag for origin `w`. -/
def doneTagDelivered {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w u v : Fin n) : Bool :=
  match delivery (protocol edge root) s u v with
  | some msg => msg.doneTags w
  | none => false

theorem doneTagDelivered_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w u v : Fin n) :
    doneTagDelivered edge root s w u v = (edge u v && ((s u).tags w).isActive) := by
  unfold doneTagDelivered
  rw [completion_delivery]
  cases he : edge u v with
  | false => simp
  | true =>
    simp only [↓reduceIte, outgoingMessage, Bool.true_and]
    cases hreg : (BFSDirectedRegistration.protocol edge root).send u (s u).reg v with
    | some regMsg => rfl
    | none =>
      cases ht : (s u).tags w with
      | active =>
        have hhas : hasActiveTag (s u) = true :=
          hasActiveTag_of_tag_active (s u) w (by rw [ht]; rfl)
        simp [hhas, ht, DoneStatus.isActive]
      | unknown =>
        cases hhas : hasActiveTag (s u) <;> simp [ht, DoneStatus.isActive]
      | spent =>
        cases hhas : hasActiveTag (s u) <;> simp [ht, DoneStatus.isActive]

/-- Number of rounds in a `t`-round prefix in which completion tag `w` is carried along `(u, v)`. -/
def doneTagEdgeSends {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    doneTagEdgeSends edge root w u v t +
      (doneTagDelivered edge root (run (protocol edge root) (fun _ => ()) t) w u v).toNat

/-- Exact prefix count for completion tag `w` on directed edge `(u, v)`. -/
theorem doneTagEdgeSends_eq_spent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    doneTagEdgeSends edge root w u v t =
      (edge u v && ((run (protocol edge root) (fun _ => ()) t u).tags w).isSpent).toNat := by
  induction t with
  | zero =>
    change 0 = (edge u v && false).toNat
    simp
  | succ t ih =>
    rw [doneTagEdgeSends, ih, doneTagDelivered_eq]
    simp only [run_succ, round]
    rw [tag_isSpent_succ_iff]
    cases he : edge u v <;>
      cases ht : (run (protocol edge root) (fun _ => ()) t u).tags w <;>
      simp [DoneStatus.isSpent, DoneStatus.isActive, DoneStatus.isKnown]

/-- One-send-per-edge property: each completion tag is carried at most once along any directed edge. -/
theorem doneTagEdgeSends_le_one {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    doneTagEdgeSends edge root w u v t ≤ 1 := by
  rw [doneTagEdgeSends_eq_spent]
  cases (edge u v && ((run (protocol edge root) (fun _ => ()) t u).tags w).isSpent) <;>
    simp

/-- The root creates no completion tag, so its tag is never delivered on any edge. -/
theorem root_doneTagDelivered_false {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v : Fin n) :
    doneTagDelivered edge root (run (protocol edge root) (fun _ => ()) t) root u v = false := by
  rw [doneTagDelivered_eq, root_tag_unknown]
  simp [DoneStatus.isActive]

theorem root_doneTagEdgeSends_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (u v : Fin n) (t : Nat) :
    doneTagEdgeSends edge root root u v t = 0 := by
  rw [doneTagEdgeSends_eq_spent, root_tag_unknown]
  simp [DoneStatus.isSpent]

/-- Number of edges carrying completion tag `w` in a single round. -/
def roundDoneTagMessages {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w : Fin n) : Nat :=
  occupied ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v))
    (fun uv => doneTagDelivered edge root s w uv.1 uv.2)

/-- Cumulative number of edge transmissions carrying completion tag `w` in a `t`-round prefix. -/
def doneTagMessages {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    doneTagMessages edge root w t +
      roundDoneTagMessages edge root (run (protocol edge root) (fun _ => ()) t) w

theorem doneTagMessages_eq_spent_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) (t : Nat) :
    doneTagMessages edge root w t =
      BFS.edgesFrom edge
        (fun u => ((run (protocol edge root) (fun _ => ()) t u).tags w).isSpent) := by
  induction t with
  | zero =>
    unfold doneTagMessages BFS.edgesFrom
    symm
    apply occupied_zero
    rintro ⟨u, v⟩
    change (edge u v && false) = false
    simp
  | succ t ih =>
    rw [doneTagMessages, ih]
    unfold BFS.edgesFrom roundDoneTagMessages
    apply occupied_split
    rintro ⟨u, v⟩
    dsimp only
    simp only [run_succ, round]
    rw [doneTagDelivered_eq, tag_isSpent_succ_iff]
    cases he : edge u v <;>
      cases ht : (run (protocol edge root) (fun _ => ()) t u).tags w <;>
      simp [DoneStatus.isSpent, DoneStatus.isActive, DoneStatus.isKnown]

/-- Across the entire network, each completion tag is carried at most once per present edge. -/
theorem doneTagMessages_le_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) (t : Nat) :
    doneTagMessages edge root w t ≤ BFS.edgesFrom edge (fun _ => true) := by
  rw [doneTagMessages_eq_spent_edges]
  unfold BFS.edgesFrom
  apply occupied_mono
  rintro ⟨u, v⟩ h
  dsimp only at h ⊢
  cases he : edge u v
  · simp [he] at h
  · simp

/-- Across the entire network, the root's completion event generates zero tag transmissions. -/
theorem root_doneTagMessages_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) :
    doneTagMessages edge root root t = 0 := by
  rw [doneTagMessages_eq_spent_edges]
  unfold BFS.edgesFrom
  apply occupied_zero
  rintro ⟨u, v⟩
  simp [root_tag_unknown, DoneStatus.isSpent]

/-- Total completion records carried in the prefix, counting each tag within its bundle. -/
def doneTagRecords {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat) : Nat :=
  ((List.finRange n).map fun w => doneTagMessages edge root w t).sum

theorem doneTagRecords_le {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat) :
    doneTagRecords edge root t ≤ n * BFS.edgesFrom edge (fun _ => true) := by
  have bound (ws : List (Fin n)) :
      (ws.map fun w => doneTagMessages edge root w t).sum ≤
        ws.length * BFS.edgesFrom edge (fun _ => true) := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (ws.length * BFS.edgesFrom edge (fun _ => true))]
      exact Nat.add_le_add (doneTagMessages_le_edges edge root w t) ih
  simpa [doneTagRecords] using bound (List.finRange n)

/-- End-to-end completion summary at and after `completionDeadline D = 2 * D + (D + 1) * (D + 1)`:
every vertex is done, its registered children match the exact BFS tree from the same execution,
and the root creates no completion tag. -/
theorem completion_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : BFSDirectedRegistration.DiameterBound edge D)
    (late : completionDeadline D ≤ t) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).done = true ∧
      BFSDirectedRegistration.allPortsReplied edge v
        (run (protocol edge root) (fun _ => ()) t v).reg = true ∧
      (∀ w, BFSDirectedRegistration.isAcceptedChild edge v
          (run (protocol edge root) (fun _ => ()) t v).reg w = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) t w).parent = some v) ∧
      (run (protocol edge root) (fun _ => ()) t v).tags root = .unknown := by
  have h2D : 2 * D ≤ t := by
    unfold completionDeadline at late
    omega
  obtain ⟨hports, hchildren⟩ :=
    BFSDirectedRegistration.registration_complete edge root D t diam h2D v
  refine ⟨all_done_by_deadline edge root D t diam late v, ?_, ?_, root_tag_unknown edge root t v⟩
  · rw [run_reg_eq]
    exact hports
  · intro w
    rw [run_reg_eq]
    exact hchildren w

end DistributedAlgorithms.BFSDirectedCompletion
