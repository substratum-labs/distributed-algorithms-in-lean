import DistributedAlgorithms.BFSParents
import DistributedAlgorithms.BFSTraffic

namespace DistributedAlgorithms.BFSDirectedRegistration

open DistributedAlgorithms.Synchronous

/-- Per-source status of a return notice at a relay vertex.
`unknown` means no notice for that source has arrived yet;
`active p` means the notice carrying parent `p` was learned in the previous step and will be relayed once now;
`spent p` means the notice carrying parent `p` was already relayed and persists silently. -/
inductive NoticeStatus (n : Nat) where
  | unknown
  | active (parent : Option (Fin n))
  | spent (parent : Option (Fin n))
  deriving DecidableEq, Repr

namespace NoticeStatus

def payload {n : Nat} : NoticeStatus n → Option (Option (Fin n))
  | .unknown => none
  | .active p => some p
  | .spent p => some p

def isKnown {n : Nat} : NoticeStatus n → Bool
  | .unknown => false
  | .active _ => true
  | .spent _ => true

def isActive {n : Nat} : NoticeStatus n → Bool
  | .active _ => true
  | _ => false

def isSpent {n : Nat} : NoticeStatus n → Bool
  | .spent _ => true
  | _ => false

def activePayload {n : Nat} : NoticeStatus n → Option (Option (Fin n))
  | .active p => some p
  | _ => none

end NoticeStatus

/-- Local state combining the plain one-shot BFS state with the local table of return notices. -/
structure State (n : Nat) where
  bfs : BFS.State n
  notices : Fin n → NoticeStatus n

/-- Physical bundled message sent on an outgoing edge in a round:
a BFS search flag together with all currently active return notices. -/
structure Message (n : Nat) where
  search : Bool
  notices : Fin n → Option (Option (Fin n))

/-- Whether any return notice at this vertex is active in the current round. -/
def hasActiveNotice {n : Nat} (s : State n) : Bool :=
  (List.finRange n).any (fun w => (s.notices w).isActive)

/-- Whether this vertex transmits a physical bundled message in the current round. -/
def hasOutgoing {n : Nat} (s : State n) : Bool :=
  s.bfs.active || hasActiveNotice s

/-- Project a bundled inbox to the search-only inbox expected by plain `BFS.firstSender`. -/
def searchInbox {n : Nat} (inbox : Fin n → Option (Message n)) : Fin n → Option Unit :=
  fun u =>
    match inbox u with
    | some msg => if msg.search then some () else none
    | none => none

/-- First incoming port in fixed port order that carried a return notice for source `w`. -/
def noticeSender {n : Nat} (inbox : Fin n → Option (Message n)) (w : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u =>
    match inbox u with
    | some msg => (msg.notices w).isSome
    | none => false

/-- Extract a received return notice for source `w` from the local inbox, if any arrived. -/
def receivedNotice {n : Nat} (inbox : Fin n → Option (Message n)) (w : Fin n) :
    Option (Option (Fin n)) :=
  match noticeSender inbox w with
  | none => none
  | some u =>
    match inbox u with
    | some msg => msg.notices w
    | none => none

/-- Update the local notice entry for source `w` at vertex `v`. -/
def updateNotice {n : Nat} (v : Fin n) (s : State n) (nextBfs : BFS.State n)
    (inbox : Fin n → Option (Message n)) (w : Fin n) : NoticeStatus n :=
  match s.notices w with
  | .active p => .spent p
  | .spent p => .spent p
  | .unknown =>
    if w == v && nextBfs.marked then
      .active nextBfs.parent
    else
      match receivedNotice inbox w with
      | some p => .active p
      | none => .unknown

private def outgoingMessage {n : Nat} (s : State n) : Option (Message n) :=
  if hasOutgoing s then
    some { search := s.bfs.active, notices := fun w => (s.notices w).activePayload }
  else none

/-- Synchronous directed BFS with bundled one-shot return-notice flooding for child registration.
Consumes only local identity, local state, and local inbox; no diameter bound or global table is supplied. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n Unit (State n) (Message n) where
  edge := edge
  init := fun v _ =>
    { bfs := (BFS.protocol edge root).init v ()
      notices := fun w => if w == v && v == root then .active none else .unknown }
  send := fun _ s _ => outgoingMessage s
  update := fun v s inbox =>
    let nextBfs := (BFS.protocol edge root).update v s.bfs (searchInbox inbox)
    { bfs := nextBfs
      notices := fun w => updateNotice v s nextBfs inbox w }

private theorem bundled_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v : Fin n) :
    delivery (protocol edge root) s u v =
      if edge u v then outgoingMessage (s u) else none := rfl

private theorem bfs_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → BFS.State n) (u v : Fin n) :
    delivery (BFS.protocol edge root) s u v =
      if edge u v then (if (s u).active then some () else none) else none := rfl

private theorem run_notice_zero {n : Nat} (edge : Fin n → Fin n → Bool) (root v w : Fin n) :
    (run (protocol edge root) (fun _ => ()) 0 v).notices w =
      if w == v && v == root then .active none else .unknown := rfl

private theorem step_notice {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (v w : Fin n) :
    (step (protocol edge root) s v).notices w =
      updateNotice v (s v) (step (protocol edge root) s v).bfs
        (fun x => delivery (protocol edge root) s x v) w := rfl

private theorem run_notice_succ {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).notices w =
      updateNotice v (run (protocol edge root) (fun _ => ()) t v)
        (run (protocol edge root) (fun _ => ()) (t + 1) v).bfs
        (fun x => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) x v) w := rfl

/-- Local accept/reject classification of an outgoing neighbor. -/
inductive Reply where
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Locally observed reply at vertex `v` for candidate port `w`.
Non-edges, unmarked senders, and ports whose notice has not arrived yet return `none`. -/
def portReply {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (st : State n) (w : Fin n) : Option Reply :=
  if edge v w && st.bfs.marked then
    match (st.notices w).payload with
    | none => none
    | some p => some (if p == some v then .accept else .reject)
  else
    none

/-- Whether vertex `v` locally considers outgoing port `w` an accepted BFS child. -/
def isAcceptedChild {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (st : State n) (w : Fin n) : Bool :=
  portReply edge v st w == some .accept

/-- Local detection predicate at `v`: `v` has joined the BFS tree and learned a final
accept or reject reply for every outgoing port of `v`. -/
def allPortsReplied {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (st : State n) : Bool :=
  st.bfs.marked &&
    (List.finRange n).all fun w => !edge v w || (portReply edge v st w).isSome

/-- External directed diameter bound hypothesis (for theorems only, never fed into the protocol). -/
def DiameterBound {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) : Prop :=
  ∀ u v : Fin n, Walk edge (fun x => x == u) D v

private theorem all_eq_true_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem allPortsReplied_iff {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n)
    (st : State n) :
    allPortsReplied edge v st = true ↔
      st.bfs.marked = true ∧ ∀ w, edge v w = true → (portReply edge v st w).isSome = true := by
  rw [allPortsReplied, Bool.and_eq_true, all_eq_true_iff]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun w he => ?_⟩
    have hw := hall w (List.mem_finRange w)
    simp [he] at hw
    exact hw
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun w _ => ?_⟩
    cases he : edge v w
    · simp
    · simp [hall w he]

theorem portReply_none_of_not_edge {n : Nat} (edge : Fin n → Fin n → Bool) (v w : Fin n)
    (st : State n) (h : edge v w = false) :
    portReply edge v st w = none := by
  simp [portReply, h]

theorem portReply_none_of_unmarked {n : Nat} (edge : Fin n → Fin n → Bool) (v w : Fin n)
    (st : State n) (h : st.bfs.marked = false) :
    portReply edge v st w = none := by
  simp [portReply, h]

private theorem hasOutgoing_of_bfs_active {n : Nat} (s : State n)
    (h : s.bfs.active = true) : hasOutgoing s = true := by
  simp [hasOutgoing, h]

private theorem hasOutgoing_of_notice_active {n : Nat} (s : State n) (w : Fin n)
    (h : (s.notices w).isActive = true) : hasOutgoing s = true := by
  rw [hasOutgoing, Bool.or_eq_true]
  right
  rw [hasActiveNotice, List.any_eq_true]
  exact ⟨w, List.mem_finRange w, h⟩

private theorem searchInbox_delivery {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v : Fin n) :
    searchInbox (fun x => delivery (protocol edge root) s x v) u =
      delivery (BFS.protocol edge root) (fun x => (s x).bfs) u v := by
  simp only [searchInbox, bundled_delivery, bfs_delivery]
  by_cases he : edge u v = true
  · by_cases ha : (s u).bfs.active = true
    · simp [he, outgoingMessage, hasOutgoing_of_bfs_active (s u) ha, ha]
    · cases ho : hasOutgoing (s u) <;> simp [he, outgoingMessage, ho, ha]
  · simp [he]

/-- The BFS component of the bundled protocol evolves identically to plain `BFS.protocol`,
retaining the exact same discovery times and `BFS.firstSender` parent tie-breaking. -/
theorem run_bfs_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).bfs =
      run (BFS.protocol edge root) (fun _ => ()) t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ, round, step]
    have hinbox :
        searchInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v) =
        (fun u => delivery (BFS.protocol edge root)
          (run (BFS.protocol edge root) (fun _ => ()) t) u v) := by
      funext u
      rw [searchInbox_delivery]
      have hfn : (fun x => (run (protocol edge root) (fun _ => ()) t x).bfs) =
          run (BFS.protocol edge root) (fun _ => ()) t := by
        funext x
        exact ih x
      rw [hfn]
    change (BFS.protocol edge root).update v
        (run (protocol edge root) (fun _ => ()) t v).bfs
        (searchInbox (fun u => delivery (protocol edge root)
          (run (protocol edge root) (fun _ => ()) t) u v)) =
      (BFS.protocol edge root).update v (run (BFS.protocol edge root) (fun _ => ()) t v)
        (fun u => delivery (BFS.protocol edge root)
          (run (BFS.protocol edge root) (fun _ => ()) t) u v)
    rw [ih v, hinbox]

private theorem bfs_marked_later {n : Nat} (edge : Fin n → Fin n → Bool) (root v : Fin n)
    {a b : Nat} (h : a ≤ b)
    (seen : (run (BFS.protocol edge root) (fun _ => ()) a v).marked = true) :
    (run (BFS.protocol edge root) (fun _ => ()) b v).marked = true := by
  induction h with
  | refl => exact seen
  | step _ ih => exact BFS.marked_persistent edge root v _ ih

private theorem bfs_inactive_after_marked {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hm : (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true) :
    (run (BFS.protocol edge root) (fun _ => ()) (t + 1) v).active = false := by
  change (if _ then { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
    else _).active = false
  split
  · rfl
  · contradiction

/-- No vertex in plain BFS ever chooses itself as its own parent, even with self-loops. -/
theorem bfs_self_not_parent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).parent ≠ some v := by
  induction t with
  | zero => simp [run, BFS.protocol]
  | succ t ih =>
    cases hm : (run (BFS.protocol edge root) (fun _ => ()) t v).marked with
    | true =>
      rw [BFS.parent_persistent edge root v t hm]
      exact ih
    | false =>
      intro hp
      have hstep := hp
      change (if (run (BFS.protocol edge root) (fun _ => ()) t v).marked then
          { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
        else match BFS.firstSender (fun u => delivery (BFS.protocol edge root)
            (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
          | none => run (BFS.protocol edge root) (fun _ => ()) t v
          | some u => ⟨true, true, some u⟩).parent = some v at hstep
      cases hf : BFS.firstSender (fun u => delivery (BFS.protocol edge root)
          (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
      | none =>
        simp [hm, hf] at hstep
        exact ih hstep
      | some u =>
        have huv : u = v := by simpa [hm, hf] using hstep
        rw [huv] at hf
        have hact : (run (BFS.protocol edge root) (fun _ => ()) t v).active = true :=
          (BFS.firstSender_edge edge root _ v v hf).2
        have hmark := BFS.active_marked edge root v t hact
        rw [hm] at hmark
        cases hmark

private theorem receivedNotice_some_exists {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (v w : Fin n) (p : Option (Fin n))
    (h : receivedNotice (fun u => delivery (protocol edge root) s u v) w = some p) :
    ∃ u, edge u v = true ∧ (s u).notices w = .active p := by
  unfold receivedNotice at h
  split at h
  · contradiction
  · rename_i u _
    split at h
    · rename_i msg hd
      change delivery (protocol edge root) s u v = some msg at hd
      rw [bundled_delivery] at hd
      by_cases he : edge u v = true
      · cases ho : hasOutgoing (s u) with
        | false => simp [he, outgoingMessage, ho] at hd
        | true =>
          have hmeq : { search := (s u).bfs.active
                        notices := fun z => ((s u).notices z).activePayload } = msg := by
            simpa [he, outgoingMessage, ho] using hd
          rw [← hmeq] at h
          change ((s u).notices w).activePayload = some p at h
          cases hn : (s u).notices w with
          | unknown => simp [hn, NoticeStatus.activePayload] at h
          | spent q => simp [hn, NoticeStatus.activePayload] at h
          | active q =>
            have hqp : q = p := by simpa [hn, NoticeStatus.activePayload] using h
            exact ⟨u, he, hn.trans (congrArg NoticeStatus.active hqp)⟩
      · simp [he] at hd
    · contradiction

private theorem receivedNotice_isSome_of_active_edge {n : Nat}
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u v w : Fin n) (p : Option (Fin n))
    (he : edge u v = true) (hact : (s u).notices w = .active p) :
    (receivedNotice (fun x => delivery (protocol edge root) s x v) w).isSome = true := by
  have hactBool : ((s u).notices w).isActive = true := by rw [hact]; rfl
  have ho : hasOutgoing (s u) = true := hasOutgoing_of_notice_active (s u) w hactBool
  have hdel : delivery (protocol edge root) s u v =
      some { search := (s u).bfs.active
             notices := fun z => ((s u).notices z).activePayload } := by
    simp [bundled_delivery, outgoingMessage, he, ho]
  have hns : (noticeSender (fun x => delivery (protocol edge root) s x v) w).isSome = true := by
    rw [noticeSender, List.find?_isSome]
    refine ⟨u, List.mem_finRange u, ?_⟩
    change (match delivery (protocol edge root) s u v with
      | some msg => (msg.notices w).isSome
      | none => false) = true
    rw [hdel]
    simp only [hact, NoticeStatus.activePayload, Option.isSome_some]
  cases hfind : noticeSender (fun x => delivery (protocol edge root) s x v) w with
  | none => rw [hfind] at hns; cases hns
  | some u' =>
    have hfind' :
        ((List.finRange n).find? fun x =>
          match delivery (protocol edge root) s x v with
          | some msg => (msg.notices w).isSome
          | none => false) = some u' := hfind
    have hpred : (match delivery (protocol edge root) s u' v with
      | some msg => (msg.notices w).isSome
      | none => false) = true :=
      List.find?_some (p := fun x : Fin n =>
        match delivery (protocol edge root) s x v with
        | some msg => (msg.notices w).isSome
        | none => false) hfind'
    unfold receivedNotice
    rw [hfind]
    change (match delivery (protocol edge root) s u' v with
      | some msg => msg.notices w
      | none => none).isSome = true
    cases hd' : delivery (protocol edge root) s u' v with
    | none => rw [hd'] at hpred; cases hpred
    | some msg => rw [hd'] at hpred; exact hpred

theorem notice_payload_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) (p : Option (Fin n))
    (h : ((run (protocol edge root) (fun _ => ()) t v).notices w).payload = some p) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).notices w).payload = some p := by
  simp only [run_notice_succ, updateNotice]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
  | unknown => simp [hn, NoticeStatus.payload] at h
  | active q => simpa [hn, NoticeStatus.payload] using h
  | spent q => simpa [hn, NoticeStatus.payload] using h

theorem notice_known_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).notices w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).notices w).isKnown = true := by
  simp only [run_notice_succ, updateNotice]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
  | unknown => simp [hn, NoticeStatus.isKnown] at h
  | active q => rfl
  | spent q => rfl

theorem notice_known_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v w : Fin n) {a b : Nat} (h : a ≤ b)
    (known : ((run (protocol edge root) (fun _ => ()) a v).notices w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) b v).notices w).isKnown = true := by
  induction h with
  | refl => exact known
  | step _ ih => exact notice_known_persistent edge root _ v w ih

theorem notice_spent_persistent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).notices w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).notices w).isSpent = true := by
  simp only [run_notice_succ, updateNotice]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
  | unknown => simp [hn, NoticeStatus.isSpent] at h
  | active q => simp [hn, NoticeStatus.isSpent] at h
  | spent q => rfl

theorem notice_spent_after_known {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n)
    (h : ((run (protocol edge root) (fun _ => ()) t v).notices w).isKnown = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).notices w).isSpent = true := by
  simp only [run_notice_succ, updateNotice]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
  | unknown => simp [hn, NoticeStatus.isKnown] at h
  | active q => rfl
  | spent q => rfl

theorem notice_spent_later {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (v w : Fin n) {a b : Nat} (h : a ≤ b)
    (hs : ((run (protocol edge root) (fun _ => ()) a v).notices w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) b v).notices w).isSpent = true := by
  induction h with
  | refl => exact hs
  | step _ ih => exact notice_spent_persistent edge root _ v w ih

/-- Provenance invariant at every round: any stored notice for source `w` witnesses that `w`
is already marked in plain BFS and carries `w`'s exact chosen parent at the same boundary. -/
theorem notice_sound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) (p : Option (Fin n))
    (h : ((run (protocol edge root) (fun _ => ()) t v).notices w).payload = some p) :
    (run (BFS.protocol edge root) (fun _ => ()) t w).marked = true ∧
      (run (BFS.protocol edge root) (fun _ => ()) t w).parent = p := by
  induction t generalizing v p with
  | zero =>
    simp only [run_notice_zero] at h
    by_cases hcond : (w == v && v == root) = true
    · simp only [hcond, ↓reduceIte] at h
      have hp : none = p := by simpa [NoticeStatus.payload] using h
      have hwv : w = v := by
        have h1 : (w == v) = true := ((Bool.and_eq_true _ _).mp hcond).1
        simpa using h1
      have hvr : v = root := by
        have h2 : (v == root) = true := ((Bool.and_eq_true _ _).mp hcond).2
        simpa using h2
      rw [hwv, hvr, ← hp]
      simp [run_zero, BFS.protocol]
    · simp only [hcond] at h
      simp [NoticeStatus.payload] at h
  | succ t ih =>
    simp only [run_notice_succ, updateNotice] at h
    cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
    | active q =>
      have hqp : q = p := by simpa [hn, NoticeStatus.payload] using h
      obtain ⟨hm, hp⟩ := ih v q (by rw [hn]; rfl)
      refine ⟨BFS.marked_persistent edge root w t hm, ?_⟩
      rw [BFS.parent_persistent edge root w t hm, hp, hqp]
    | spent q =>
      have hqp : q = p := by simpa [hn, NoticeStatus.payload] using h
      obtain ⟨hm, hp⟩ := ih v q (by rw [hn]; rfl)
      refine ⟨BFS.marked_persistent edge root w t hm, ?_⟩
      rw [BFS.parent_persistent edge root w t hm, hp, hqp]
    | unknown =>
      rw [hn, run_bfs_eq] at h
      by_cases hcond : (w == v && (run (BFS.protocol edge root) (fun _ => ()) (t + 1) v).marked) = true
      · simp only [hcond, ↓reduceIte] at h
        have hp : (run (BFS.protocol edge root) (fun _ => ()) (t + 1) v).parent = p := by
          simpa [NoticeStatus.payload] using h
        have hwv : w = v := by
          have h1 : (w == v) = true := ((Bool.and_eq_true _ _).mp hcond).1
          simpa using h1
        have hm : (run (BFS.protocol edge root) (fun _ => ()) (t + 1) v).marked = true :=
          ((Bool.and_eq_true _ _).mp hcond).2
        rw [hwv]
        exact ⟨hm, hp⟩
      · simp only [hcond] at h
        cases hr : receivedNotice (fun u => delivery (protocol edge root)
            (run (protocol edge root) (fun _ => ()) t) u v) w with
        | none => simp [hr, NoticeStatus.payload] at h
        | some q =>
          have hqp : q = p := by simpa [hr, NoticeStatus.payload] using h
          obtain ⟨u, _, hact⟩ := receivedNotice_some_exists edge root _ v w q hr
          obtain ⟨hm, hp⟩ := ih u q (by rw [hact]; rfl)
          refine ⟨BFS.marked_persistent edge root w t hm, ?_⟩
          rw [BFS.parent_persistent edge root w t hm, hp, hqp]

/-- A vertex holds its own return notice if and only if it is marked in plain BFS. -/
theorem own_notice_iff_marked {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n) :
    ((run (protocol edge root) (fun _ => ()) t v).notices v).isKnown = true ↔
      (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true := by
  constructor
  · intro hk
    cases hn : (run (protocol edge root) (fun _ => ()) t v).notices v with
    | unknown => simp [hn, NoticeStatus.isKnown] at hk
    | active p => exact (notice_sound edge root t v v p (by rw [hn]; rfl)).1
    | spent p => exact (notice_sound edge root t v v p (by rw [hn]; rfl)).1
  · intro hm
    cases t with
    | zero =>
      have hvr : v = root := by simpa [run_zero, BFS.protocol] using hm
      subst hvr
      simp [run_zero, protocol, NoticeStatus.isKnown]
    | succ t =>
      simp only [run_notice_succ, updateNotice]
      cases hn : (run (protocol edge root) (fun _ => ()) t v).notices v with
      | active p => rfl
      | spent p => rfl
      | unknown =>
        rw [run_bfs_eq]
        have hcond : (v == v && (run (BFS.protocol edge root) (fun _ => ()) (t + 1) v).marked) = true := by
          simp only [beq_self_eq_true, hm, Bool.and_self]
        simp only [hcond, ↓reduceIte]
        rfl

/-- Every marked vertex rejects any self-loop port as a BFS child. -/
theorem self_loop_rejected {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v : Fin n)
    (hloop : edge v v = true)
    (hmark : (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true) :
    portReply edge v (run (protocol edge root) (fun _ => ()) t v) v = some .reject := by
  have hk : ((run (protocol edge root) (fun _ => ()) t v).notices v).isKnown = true :=
    (own_notice_iff_marked edge root t v).mpr hmark
  have hmark' : (run (protocol edge root) (fun _ => ()) t v).bfs.marked = true := by
    rw [run_bfs_eq]; exact hmark
  unfold portReply
  simp only [hloop, hmark', Bool.and_self, ↓reduceIte]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices v with
  | unknown => simp [hn, NoticeStatus.isKnown] at hk
  | active p =>
    have hp := (notice_sound edge root t v v p (by rw [hn]; rfl)).2
    have hne : p ≠ some v := by rw [← hp]; exact bfs_self_not_parent edge root t v
    have hbeq : ¬((p == some v) = true) := fun h1 => hne (by simpa using h1)
    simp only [NoticeStatus.payload]
    simp [hbeq]
  | spent p =>
    have hp := (notice_sound edge root t v v p (by rw [hn]; rfl)).2
    have hne : p ≠ some v := by rw [← hp]; exact bfs_self_not_parent edge root t v
    have hbeq : ¬((p == some v) = true) := fun h1 => hne (by simpa using h1)
    simp only [NoticeStatus.payload]
    simp [hbeq]

/-- Reply soundness at every round: any observed reply corresponds to an actual outgoing edge
whose target is already marked in plain BFS, and its accept/reject value permanently matches
whether the sender is the target's BFS parent. -/
theorem reply_sound {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (v w : Fin n) (r : Reply)
    (h : portReply edge v (run (protocol edge root) (fun _ => ()) t v) w = some r) :
    edge v w = true ∧
      (run (BFS.protocol edge root) (fun _ => ()) t w).marked = true ∧
      ∀ t', t ≤ t' →
        (r = .accept ↔ (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v) := by
  unfold portReply at h
  by_cases hguard : (edge v w && (run (protocol edge root) (fun _ => ()) t v).bfs.marked) = true
  · simp only [hguard, ↓reduceIte] at h
    have he : edge v w = true := ((Bool.and_eq_true _ _).mp hguard).1
    cases hp : ((run (protocol edge root) (fun _ => ()) t v).notices w).payload with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h
      obtain ⟨hm, hpar⟩ := notice_sound edge root t v w p hp
      refine ⟨he, hm, fun t' hle => ?_⟩
      rw [BFS.parent_stable edge root w hle hm, hpar]
      have hr : (if p == some v then Reply.accept else Reply.reject) = r := by
        simpa using h
      by_cases heq : p = some v
      · have hbeq : (p == some v) = true := by simp [heq]
        simp [hbeq] at hr
        rw [← hr]
        simp [heq]
      · have hbeq : ¬((p == some v) = true) := fun h1 => heq (by simpa using h1)
        simp [hbeq] at hr
        rw [← hr]
        simp [heq]
  · simp only [hguard] at h
    cases h

/-- Whenever vertex `v` locally detects `allPortsReplied`, its accepted ports are exact BFS children
at the current round and at every subsequent round. -/
theorem children_exact_of_allPortsReplied {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n)
    (done : allPortsReplied edge v (run (protocol edge root) (fun _ => ()) t v) = true)
    (t' : Nat) (later : t ≤ t') (w : Fin n) :
    isAcceptedChild edge v (run (protocol edge root) (fun _ => ()) t v) w = true ↔
      (run (BFS.protocol edge root) (fun _ => ()) t' w).parent = some v := by
  have hall := ((allPortsReplied_iff edge v (run (protocol edge root) (fun _ => ()) t v)).mp done).2
  cases he : edge v w with
  | false =>
    have hnone := portReply_none_of_not_edge edge v w (run (protocol edge root) (fun _ => ()) t v) he
    constructor
    · intro hacc
      simp [isAcceptedChild, hnone] at hacc
    · intro hpar
      have hedge := BFS.parent_edge edge root t' v w hpar
      rw [he] at hedge
      cases hedge
  | true =>
    have hsome := hall w he
    cases hr : portReply edge v (run (protocol edge root) (fun _ => ()) t v) w with
    | none => rw [hr] at hsome; cases hsome
    | some r =>
      have hsound := (reply_sound edge root t v w r hr).2.2 t' later
      rw [← hsound]
      unfold isAcceptedChild
      rw [hr]
      cases r <;> simp

/-- Propagation invariant splitting active vs spent: once a relay's notice for `w` is spent,
every outgoing neighbor already holds a known notice for `w`. -/
theorem spent_neighbor_known {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v w : Fin n)
    (he : edge u v = true)
    (hspent : ((run (protocol edge root) (fun _ => ()) t u).notices w).isSpent = true) :
    ((run (protocol edge root) (fun _ => ()) t v).notices w).isKnown = true := by
  induction t with
  | zero =>
    simp only [run_notice_zero] at hspent
    by_cases hcond : (w == u && u == root) = true
    · simp only [hcond, ↓reduceIte] at hspent
      simp [NoticeStatus.isSpent] at hspent
    · simp only [hcond] at hspent
      simp [NoticeStatus.isSpent] at hspent
  | succ t ih =>
    simp only [run_notice_succ, updateNotice] at hspent ⊢
    cases hu : (run (protocol edge root) (fun _ => ()) t u).notices w with
    | unknown =>
      rw [hu] at hspent
      by_cases hcond : (w == u &&
          ((run (protocol edge root) (fun _ => ()) (t + 1) u).bfs).marked) = true
      · simp only [hcond, ↓reduceIte] at hspent
        simp [NoticeStatus.isSpent] at hspent
      · simp only [hcond] at hspent
        cases hr : receivedNotice (fun x => delivery (protocol edge root)
            (run (protocol edge root) (fun _ => ()) t) x u) w with
        | none => simp [hr, NoticeStatus.isSpent] at hspent
        | some p => simp [hr, NoticeStatus.isSpent] at hspent
    | spent p =>
      have hvprev : ((run (protocol edge root) (fun _ => ()) t v).notices w).isKnown = true :=
        ih (by rw [hu]; rfl)
      cases hv : (run (protocol edge root) (fun _ => ()) t v).notices w with
      | unknown => simp [hv, NoticeStatus.isKnown] at hvprev
      | active q => rfl
      | spent q => rfl
    | active p =>
      have hrec := receivedNotice_isSome_of_active_edge edge root
        (run (protocol edge root) (fun _ => ()) t) u v w p he hu
      cases hv : (run (protocol edge root) (fun _ => ()) t v).notices w with
      | active q => rfl
      | spent q => rfl
      | unknown =>
        by_cases hcond : (w == v &&
            ((run (protocol edge root) (fun _ => ()) (t + 1) v).bfs).marked) = true
        · simp only [hcond, ↓reduceIte]
          rfl
        · simp only [hcond]
          cases hr : receivedNotice (fun x => delivery (protocol edge root)
              (run (protocol edge root) (fun _ => ()) t) x v) w with
          | none => rw [hr] at hrec; cases hrec
          | some q => rfl

/-- One-hop notice propagation: if `u` holds a notice for `w` at round `t`, then every
outgoing neighbor `v` of `u` holds a notice for `w` by round `t + 1`. -/
theorem notice_edge_next {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) (u v w : Fin n)
    (hu : ((run (protocol edge root) (fun _ => ()) t u).notices w).isKnown = true)
    (he : edge u v = true) :
    ((run (protocol edge root) (fun _ => ()) (t + 1) v).notices w).isKnown = true := by
  have hspent : ((run (protocol edge root) (fun _ => ()) (t + 1) u).notices w).isSpent = true :=
    notice_spent_after_known edge root t u w hu
  exact spent_neighbor_known edge root (t + 1) u v w he hspent

/-- Multi-hop notice propagation along any directed walk starting from a vertex that already
holds notice `w`. -/
theorem notice_of_walk {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t₀ k : Nat) (s v w : Fin n)
    (hstart : ((run (protocol edge root) (fun _ => ()) t₀ s).notices w).isKnown = true)
    (hwalk : Walk edge (fun x => x == s) k v) :
    ((run (protocol edge root) (fun _ => ()) (t₀ + k) v).notices w).isKnown = true := by
  induction hwalk with
  | seed u hu =>
    have hus : u = s := by simpa using hu
    simpa [hus] using hstart
  | wait _ ih =>
    exact notice_known_persistent edge root _ _ w ih
  | hop _ he ih =>
    exact notice_edge_next edge root _ _ _ w ih he

/-- Under external diameter bound `D`, every vertex holds every source's notice by round `2 * D`. -/
theorem notice_known_by_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D ≤ t) (v w : Fin n) :
    ((run (protocol edge root) (fun _ => ()) t v).notices w).isKnown = true := by
  have hmarkW : (run (BFS.protocol edge root) (fun _ => ()) D w).marked = true :=
    (BFS.marked_iff_walk edge root D w).mpr (diam root w)
  have hownW : ((run (protocol edge root) (fun _ => ()) D w).notices w).isKnown = true :=
    (own_notice_iff_marked edge root D w).mpr hmarkW
  have h2D : ((run (protocol edge root) (fun _ => ()) (D + D) v).notices w).isKnown = true :=
    notice_of_walk edge root D D w v w hownW (diam w v)
  exact notice_known_later edge root v w (show D + D ≤ t by omega) h2D

/-- Under external diameter bound `D`, every vertex locally detects completion of outgoing
port registration by round `2 * D`. -/
theorem allPortsReplied_by_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D ≤ t) (v : Fin n) :
    allPortsReplied edge v (run (protocol edge root) (fun _ => ()) t v) = true := by
  rw [allPortsReplied_iff]
  have hmarkV : (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true :=
    bfs_marked_later edge root v (show D ≤ t by omega)
      ((BFS.marked_iff_walk edge root D v).mpr (diam root v))
  have hmarkV' : (run (protocol edge root) (fun _ => ()) t v).bfs.marked = true := by
    rw [run_bfs_eq]; exact hmarkV
  refine ⟨hmarkV', fun w he => ?_⟩
  have hknown := notice_known_by_deadline edge root D t diam late v w
  unfold portReply
  simp only [he, hmarkV', Bool.and_self, ↓reduceIte]
  cases hn : (run (protocol edge root) (fun _ => ()) t v).notices w with
  | unknown => simp [hn, NoticeStatus.isKnown] at hknown
  | active p => simp [NoticeStatus.payload]
  | spent p => simp [NoticeStatus.payload]

/-- Registration completeness at and after `2 * D`: every vertex has learned a final
accept/reject reply for every outgoing port, and its accepted ports are exactly its
children in the plain one-shot BFS tree. -/
theorem registration_complete {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D ≤ t) (v : Fin n) :
    allPortsReplied edge v (run (protocol edge root) (fun _ => ()) t v) = true ∧
      ∀ w, isAcceptedChild edge v (run (protocol edge root) (fun _ => ()) t v) w = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) t w).parent = some v := by
  have hdone := allPortsReplied_by_deadline edge root D t diam late v
  exact ⟨hdone, fun w => children_exact_of_allPortsReplied edge root t v hdone t (Nat.le_refl t) w⟩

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

/-- At round `2 * D + 1` and every later round, no vertex has an active search or active notice. -/
theorem hasOutgoing_false_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D + 1 ≤ t) (v : Fin n) :
    hasOutgoing (run (protocol edge root) (fun _ => ()) t v) = false := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hk : 2 * D ≤ k := by omega
  have hmarkK : (run (BFS.protocol edge root) (fun _ => ()) k v).marked = true :=
    bfs_marked_later edge root v (show D ≤ k by omega)
      ((BFS.marked_iff_walk edge root D v).mpr (diam root v))
  have hbfsInactive : (run (protocol edge root) (fun _ => ()) (k + 1) v).bfs.active = false := by
    rw [run_bfs_eq]
    exact bfs_inactive_after_marked edge root k v hmarkK
  have hnotActive : hasActiveNotice (run (protocol edge root) (fun _ => ()) (k + 1) v) = false := by
    apply Bool.eq_false_iff.mpr
    intro hact
    rw [hasActiveNotice, List.any_eq_true] at hact
    obtain ⟨w, _, hw⟩ := hact
    have hknown : ((run (protocol edge root) (fun _ => ()) k v).notices w).isKnown = true :=
      notice_known_by_deadline edge root D k diam hk v w
    have hspent : ((run (protocol edge root) (fun _ => ()) (k + 1) v).notices w).isSpent = true :=
      notice_spent_after_known edge root k v w hknown
    cases hn : (run (protocol edge root) (fun _ => ()) (k + 1) v).notices w <;>
      simp only [hn, NoticeStatus.isSpent, NoticeStatus.isActive, Bool.false_eq_true] at hspent hw ⊢
  simp only [hasOutgoing, hbfsInactive, hnotActive, Bool.or_self]

/-- Every round at or after `2 * D + 1` sends zero physical bundled messages. -/
theorem quiet_after_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D + 1 ≤ t) :
    roundMessages (protocol edge root) (run (protocol edge root) (fun _ => ()) t) = 0 := by
  unfold roundMessages
  apply occupied_zero
  rintro ⟨u, v⟩
  dsimp only
  have ho := hasOutgoing_false_after_deadline edge root D t diam late u
  cases he : edge u v <;> simp [bundled_delivery, outgoingMessage, he, ho]

/-- Every single round sends at most one bundled physical message per present directed edge. -/
theorem roundMessages_le_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) :
    roundMessages (protocol edge root) s ≤ BFS.edgesFrom edge (fun _ => true) := by
  unfold roundMessages BFS.edgesFrom
  apply occupied_mono
  rintro ⟨u, v⟩ h
  dsimp only at h ⊢
  cases he : edge u v
  · simp [delivery, protocol, he] at h
  · simp

/-- In any `t`-round prefix, cumulative physical sends are at most `t` times the edge count. -/
theorem messages_le_rounds_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (t : Nat) :
    messages (protocol edge root) (fun _ => ()) t ≤
      t * BFS.edgesFrom edge (fun _ => true) := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    rw [messages, Nat.succ_mul]
    exact Nat.add_le_add ih (roundMessages_le_edges edge root _)

/-- Cumulative physical message traffic freezes at round `2 * D + 1`. -/
theorem messages_eq_at_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) (late : 2 * D + 1 ≤ t) :
    messages (protocol edge root) (fun _ => ()) t =
      messages (protocol edge root) (fun _ => ()) (2 * D + 1) := by
  induction late with
  | refl => rfl
  | step hm ih =>
    rw [messages, ih, quiet_after_deadline edge root D _ diam hm, Nat.add_zero]

/-- For every finite prefix, actual physical sends along present edges are at most
`(2 * D + 1)` times the number of present directed edges. -/
theorem messages_le_deadline {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D t : Nat) (diam : DiameterBound edge D) :
    messages (protocol edge root) (fun _ => ()) t ≤
      (2 * D + 1) * BFS.edgesFrom edge (fun _ => true) := by
  by_cases hle : t ≤ 2 * D + 1
  · exact Nat.le_trans (messages_le_rounds_edges edge root t)
      (Nat.mul_le_mul_right _ hle)
  · rw [messages_eq_at_deadline edge root D t diam (by omega)]
    exact messages_le_rounds_edges edge root (2 * D + 1)

/-- Whether a bundled delivery on `(u, v)` carries a return notice for source `w`. -/
def noticeDelivered {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w u v : Fin n) : Bool :=
  match delivery (protocol edge root) s u v with
  | some msg => (msg.notices w).isSome
  | none => false

/-- Number of rounds in a `t`-round prefix in which a return notice for source `w` is
carried along directed edge `(u, v)`. -/
def tagEdgeSends {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    tagEdgeSends edge root w u v t +
      (noticeDelivered edge root (run (protocol edge root) (fun _ => ()) t) w u v).toNat

theorem noticeDelivered_eq {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w u v : Fin n) :
    noticeDelivered edge root s w u v = (edge u v && ((s u).notices w).isActive) := by
  unfold noticeDelivered
  rw [bundled_delivery]
  cases he : edge u v with
  | false => simp
  | true =>
    cases hn : (s u).notices w with
    | unknown =>
      cases ho : hasOutgoing (s u) <;>
        simp [ho, outgoingMessage, hn, NoticeStatus.isActive, NoticeStatus.activePayload]
    | spent p =>
      cases ho : hasOutgoing (s u) <;>
        simp [ho, outgoingMessage, hn, NoticeStatus.isActive, NoticeStatus.activePayload]
    | active p =>
      have hact : ((s u).notices w).isActive = true := by rw [hn]; rfl
      have ho : hasOutgoing (s u) = true := hasOutgoing_of_notice_active (s u) w hact
      simp [ho, outgoingMessage, hn, NoticeStatus.isActive, NoticeStatus.activePayload]

private theorem notice_step_isSpent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (u w : Fin n) :
    ((step (protocol edge root) s u).notices w).isSpent = ((s u).notices w).isKnown := by
  simp only [step_notice, updateNotice]
  cases hn : (s u).notices w with
  | active p => rfl
  | spent p => rfl
  | unknown =>
    simp only [NoticeStatus.isKnown]
    by_cases hcond : (w == u &&
        (step (protocol edge root) s u).bfs.marked) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond]
      cases hr : receivedNotice (fun x => delivery (protocol edge root) s x u) w <;> rfl

/-- Exact prefix count for component sends of tag `w` on directed edge `(u, v)`. -/
theorem tagEdgeSends_eq_spent {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    tagEdgeSends edge root w u v t =
      (edge u v && ((run (protocol edge root) (fun _ => ()) t u).notices w).isSpent).toNat := by
  induction t with
  | zero =>
    simp only [tagEdgeSends, run_notice_zero]
    by_cases hcond : (w == u && u == root) = true
    · simp only [hcond, ↓reduceIte]; simp [NoticeStatus.isSpent]
    · simp only [hcond]; simp [NoticeStatus.isSpent]
  | succ t ih =>
    rw [tagEdgeSends, ih, noticeDelivered_eq]
    simp only [run_succ, round]
    rw [notice_step_isSpent]
    cases he : edge u v <;>
      cases hn : (run (protocol edge root) (fun _ => ()) t u).notices w <;>
      simp [NoticeStatus.isSpent, NoticeStatus.isActive, NoticeStatus.isKnown]

/-- Each return-notice tag is carried at most once along any directed edge in any prefix. -/
theorem tagEdgeSends_le_one {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w u v : Fin n) (t : Nat) :
    tagEdgeSends edge root w u v t ≤ 1 := by
  rw [tagEdgeSends_eq_spent]
  cases (edge u v && ((run (protocol edge root) (fun _ => ()) t u).notices w).isSpent) <;>
    simp

/-- Number of edges carrying return notice `w` in a single round. -/
def roundTagMessages {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (s : Fin n → State n) (w : Fin n) : Nat :=
  occupied ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v))
    (fun uv => noticeDelivered edge root s w uv.1 uv.2)

/-- Cumulative number of edge transmissions carrying return notice `w` in a `t`-round prefix. -/
def tagMessages {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    tagMessages edge root w t +
      roundTagMessages edge root (run (protocol edge root) (fun _ => ()) t) w

theorem tagMessages_eq_spent_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) (t : Nat) :
    tagMessages edge root w t =
      BFS.edgesFrom edge
        (fun u => ((run (protocol edge root) (fun _ => ()) t u).notices w).isSpent) := by
  induction t with
  | zero =>
    unfold tagMessages BFS.edgesFrom
    symm
    apply occupied_zero
    rintro ⟨u, v⟩
    dsimp only
    simp only [run_notice_zero]
    by_cases hcond : (w == u && u == root) = true
    · simp only [hcond, ↓reduceIte]; simp [NoticeStatus.isSpent]
    · simp only [hcond]; simp [NoticeStatus.isSpent]
  | succ t ih =>
    rw [tagMessages, ih]
    unfold BFS.edgesFrom roundTagMessages
    apply occupied_split
    rintro ⟨u, v⟩
    dsimp only
    simp only [run_succ, round]
    rw [noticeDelivered_eq, notice_step_isSpent]
    cases he : edge u v <;>
      cases hn : (run (protocol edge root) (fun _ => ()) t u).notices w <;>
      simp [NoticeStatus.isSpent, NoticeStatus.isActive, NoticeStatus.isKnown]

/-- Across the entire network, each return-notice tag is carried at most once per present edge. -/
theorem tagMessages_le_edges {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (w : Fin n) (t : Nat) :
    tagMessages edge root w t ≤ BFS.edgesFrom edge (fun _ => true) := by
  rw [tagMessages_eq_spent_edges]
  unfold BFS.edgesFrom
  apply occupied_mono
  rintro ⟨u, v⟩ h
  dsimp only at h ⊢
  cases he : edge u v
  · simp [he] at h
  · simp

end DistributedAlgorithms.BFSDirectedRegistration
