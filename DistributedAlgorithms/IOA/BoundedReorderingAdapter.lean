import DistributedAlgorithms.IOA.DataLink
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Infix
import Mathlib.Order.Monotone.Basic

/-! The bounded-packet query adapter of Afek et al., *Reliable Communication
over Unreliable Channels* (1994), and Lynch, *Distributed Algorithms*, §22.4.2.

One query authorizes one reply with the sender's latest value. The receiver
keeps a snapshot of the outstanding query count at its previous output. A
value crosses the threshold only when at least one reply for it spent a
query sent after that output. This provides the witness for ordered virtual
delivery even when either physical channel loses and reorders packets.
-/

namespace DistributedAlgorithms.IOA.DataLink.BoundedReordering

open DistributedAlgorithms.IOA.DataLink

/-! ## Non-Duplicating Channel Primitives and List Helpers -/

/-- Consume one occurrence from an unordered channel without duplication. -/
inductive Remove {α : Type} (x : α) : List α → List α → Prop
  | here (before after : List α) :
      Remove x (before ++ x :: after) (before ++ after)

theorem Remove.mem {α : Type} {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) :
    x ∈ l₁ := by
  cases h
  simp

theorem Remove.length {α : Type} {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) :
    l₁.length = l₂.length + 1 := by
  cases h
  simp
  omega

theorem Remove.mem_iff {α : Type} {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) (y : α) :
    y ∈ l₁ ↔ y = x ∨ y ∈ l₂ := by
  cases h with
  | here before after =>
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (hb | rfl | ha)
        · exact Or.inr (Or.inl hb)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ha)
      · rintro (rfl | hb | ha)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hb
        · exact Or.inr (Or.inr ha)

theorem Remove.sublist {α : Type} {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) :
    l₂.Sublist l₁ := by
  cases h with
  | here before after =>
      exact List.Sublist.append (List.Sublist.refl before) (.cons x (List.Sublist.refl after))

theorem Remove.subset {α : Type} {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) :
    l₂ ⊆ l₁ :=
  h.sublist.subset

theorem Remove.map {α β : Type} (f : α → β) {x : α} {l₁ l₂ : List α} (h : Remove x l₁ l₂) :
    Remove (f x) (l₁.map f) (l₂.map f) := by
  cases h with
  | here before after =>
      simpa only [List.map_append, List.map_cons] using
        Remove.here (before.map f) (after.map f)

theorem Remove.append_left {α : Type} (pre : List α) {x : α} {l₁ l₂ : List α}
    (h : Remove x l₁ l₂) : Remove x (pre ++ l₁) (pre ++ l₂) := by
  cases h with
  | here before after =>
      simpa only [List.append_assoc] using Remove.here (pre ++ before) after

theorem Remove.append_right {α : Type} (post : List α) {x : α} {l₁ l₂ : List α}
    (h : Remove x l₁ l₂) : Remove x (l₁ ++ post) (l₂ ++ post) := by
  cases h with
  | here before after =>
      simpa only [List.append_assoc, List.cons_append] using Remove.here before (after ++ post)

theorem Remove.filter_length {α : Type} {x : α} {l₁ l₂ : List α}
    (h : Remove x l₁ l₂) (p : α → Bool) :
    (l₁.filter p).length = (l₂.filter p).length + if p x then 1 else 0 := by
  cases h with
  | here before after =>
      simp only [List.filter_append, List.filter_cons, List.length_append]
      cases p x <;> simp [Nat.add_assoc]

theorem Remove.nodup_elim {α : Type} {x : α} {l₁ l₂ : List α}
    (h : Remove x l₁ l₂) (hnd : l₁.Nodup) : l₂.Nodup ∧ x ∉ l₂ := by
  cases h with
  | here before after =>
      obtain ⟨hb, hxa, hcross⟩ := List.pairwise_append.mp hnd
      obtain ⟨hxnot, ha⟩ := List.pairwise_cons.mp hxa
      refine ⟨List.pairwise_append.mpr ⟨hb, ha, fun a ha' b hb' =>
        hcross a ha' b (List.mem_cons_of_mem x hb')⟩, ?_⟩
      intro hx
      rcases List.mem_append.mp hx with hxb | hxa'
      · exact hcross x hxb x List.mem_cons_self rfl
      · exact hxnot x hxa' rfl

theorem Remove.nodup_intro {α : Type} {x : α} {l₁ l₂ : List α}
    (h : Remove x l₁ l₂) (hnd : l₂.Nodup) (hx : x ∉ l₂) : l₁.Nodup := by
  cases h with
  | here before after =>
      obtain ⟨hb, ha, hcross⟩ := List.pairwise_append.mp hnd
      have hxb : x ∉ before := fun hm => hx (List.mem_append.mpr (Or.inl hm))
      have hxa : x ∉ after := fun hm => hx (List.mem_append.mpr (Or.inr hm))
      refine List.pairwise_append.mpr ⟨hb, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, ha⟩
        intro b hb' heq
        subst heq
        exact hxa hb'
      · intro a ha' b hb'
        rcases List.mem_cons.mp hb' with rfl | hb''
        · intro heq
          subst heq
          exact hxb ha'
        · exact hcross a ha' b hb''

/-- Extract a complete duplicate-free list from `Fintype`. -/
private theorem exists_complete_list (α : Type) [Fintype α] :
    ∃ l : List α, l.Nodup ∧ ∀ x : α, x ∈ l := by
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset α).val
  refine ⟨l, ?_, ?_⟩
  · have hnd : (Finset.univ : Finset α).val.Nodup := (Finset.univ : Finset α).nodup
    rw [← hl] at hnd
    exact hnd
  · intro x
    have hx : x ∈ (Finset.univ : Finset α).val := Finset.mem_univ x
    rw [← hl] at hx
    exact hx

private def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

private theorem listSum_congr {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → listSum f l = listSum g l
  | [], _ => rfl
  | a :: as, h => by
      dsimp only [listSum]
      rw [h a List.mem_cons_self,
          listSum_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSum_le_bound {α : Type} (f : α → Nat) (bound : Nat) :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ bound) → listSum f l ≤ l.length * bound
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      have ha : f a ≤ bound := h a List.mem_cons_self
      have ih := listSum_le_bound f bound (fun x hx => h x (List.mem_cons_of_mem a hx))
      dsimp only [listSum, List.length]
      rw [Nat.succ_mul]
      omega

private theorem listSum_update_succ {α : Type} [DecidableEq α] (f : α → Nat) (target : α) :
    ∀ {l : List α}, l.Nodup → target ∈ l →
      listSum (fun x => if x = target then f x + 1 else f x) l = listSum f l + 1
  | [], _, hmem => by cases hmem
  | a :: as, hnd, hmem => by
      obtain ⟨hanot, hnd_as⟩ := List.pairwise_cons.mp hnd
      dsimp only [listSum]
      by_cases hEq : a = target
      · subst hEq
        have htail : listSum (fun x => if x = a then f x + 1 else f x) as = listSum f as := by
          apply listSum_congr
          intro x hx
          have hne : x ≠ a := fun h => hanot x hx h.symm
          simp [hne]
        simp [htail]
        omega
      · have htail_mem : target ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact False.elim (hEq rfl)
          · exact ht
        have ih := listSum_update_succ f target hnd_as htail_mem
        simp [hEq, ih]
        omega

/-- Drop a prefix until reaching the element with timestamp `v`. -/
private def dropUntilSentAt {P : Type} (v : Nat) : List (Occurrence P) → List (Occurrence P)
  | [] => []
  | p :: ps => if p.sentAt = v then p :: ps else dropUntilSentAt v ps

private theorem dropUntilSentAt_spec {P : Type} {v : Nat} {p : Occurrence P} :
    ∀ {wire : List (Occurrence P)},
      wire.Pairwise (fun a b => a.sentAt < b.sentAt) →
      p ∈ wire →
      p.sentAt = v →
      ∃ i, wire[i]? = some p ∧ wire.drop i = dropUntilSentAt v wire
  | [], _, hmem, _ => by cases hmem
  | a :: as, hord, hmem, hv => by
      obtain ⟨ha_lt, hord_as⟩ := List.pairwise_cons.mp hord
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨0, rfl, ?_⟩
        simp [dropUntilSentAt, hv]
      · have hlt : a.sentAt < p.sentAt := ha_lt p htail
        have hne : a.sentAt ≠ v := by omega
        obtain ⟨j, hj, hdrop⟩ := dropUntilSentAt_spec hord_as htail hv
        refine ⟨j + 1, ?_, ?_⟩
        · simpa using hj
        · simp [dropUntilSentAt, hne, hdrop]

private theorem mem_drop_of_pairwise {P : Type} :
    ∀ {wire : List (Occurrence P)} {i : Nat} {p q : Occurrence P},
      wire.Pairwise (fun a b => a.sentAt < b.sentAt) →
      wire[i]? = some p →
      q ∈ wire →
      p.sentAt ≤ q.sentAt →
      q ∈ wire.drop i
  | _, 0, _, _, _, _, hq, _ => by simpa using hq
  | [], _ + 1, _, _, _, hi, _, _ => by simp at hi
  | a :: as, j + 1, p, q, hord, hi, hq, hle => by
      obtain ⟨ha_lt, hord_as⟩ := List.pairwise_cons.mp hord
      have hj : as[j]? = some p := by simpa using hi
      obtain ⟨hbound, hval⟩ := List.getElem?_eq_some_iff.mp hj
      have hp_as : p ∈ as := hval ▸ List.getElem_mem hbound
      have ha_lt_p : a.sentAt < p.sentAt := ha_lt p hp_as
      have hq_as : q ∈ as := by
        rcases List.mem_cons.mp hq with rfl | htail
        · omega
        · exact htail
      simpa using mem_drop_of_pairwise hord_as hj hq_as hle


/-! ## Core Bounded-Alphabet Query Adapter (Lynch Section 22.4.2) -/

namespace QueryAdapter

/-- A response occurrence on the response channel. Only `body` is physically
transmitted and inspected by the receiver; `sentAt`, `queryAt`, and `virtualAt`
are ghost metadata recording the response send step, the spent query send step,
and the sender's latest virtual send step. -/
structure ResponseOcc (B : Type) where
  sentAt : Nat
  queryAt : Nat
  virtualAt : Nat
  body : B
  deriving DecidableEq

/-- Physical response occurrence seen by channel fair-loss predicates. -/
def ResponseOcc.toOccurrence {B : Type} (r : ResponseOcc B) : Occurrence B :=
  ⟨r.sentAt, r.body⟩

/-- State of the query adapter over two non-duplicating unordered channels.
Physically:
- sender holds `latest.map (·.body)` and credit count `credits.length`;
- receiver holds `pending`, `old`, and `count`;
- query wire carries a single query symbol `Unit`;
- response wire carries bodies of type `B`. -/
structure State (B : Type) where
  latest : Option (Occurrence B)
  credits : List Nat
  pending : Nat
  old : Nat
  count : B → Nat
  queryWire : List (Occurrence Unit)
  respWire : List (ResponseOcc B)

def State.empty {B : Type} : State B where
  latest := none
  credits := []
  pending := 0
  old := 0
  count := fun _ => 0
  queryWire := []
  respWire := []

def updateCount {B : Type} [DecidableEq B] (count : B → Nat) (b : B) : B → Nat :=
  fun x => if x = b then count x + 1 else count x

inductive Action (B : Type)
  | virtualSend (body : B)
  | sendQuery
  | loseQuery
  | receiveQuery (q : Occurrence Unit)
  | sendResponse (r : ResponseOcc B)
  | loseResponse
  | receiveResponse (r : ResponseOcc B)
  | deliverResponse (r : ResponseOcc B)
  | idle

/-- Response occurrence consumed by the receiver (whether or not it crosses `old`). -/
def Action.consumedResponse {B : Type} : Action B → Option (ResponseOcc B)
  | .receiveResponse r => some r
  | .deliverResponse r => some r
  | _ => none

/-- Virtual output emitted by the receiver on threshold crossing. -/
def Action.virtualOutput {B : Type} : Action B → Option B
  | .deliverResponse r => some r.body
  | _ => none

/-- Transition relation of the query adapter. All endpoint guards and emitted
packet bodies depend strictly on physical fields (`credits.length > 0`,
`latest.isSome`, `body`, `pending`, `old`, `count`), never on ghost timestamps. -/
inductive Step {B : Type} [DecidableEq B] (t : Nat) (s : State B) :
    Action B → State B → Prop
  | virtualSend (b : B) :
      Step t s (.virtualSend b) { s with latest := some ⟨t, b⟩ }
  | sendQuery :
      Step t s .sendQuery
        { s with
          pending := s.pending + 1
          queryWire := s.queryWire ++ [⟨t, ()⟩] }
  | loseQuery {wire : List (Occurrence Unit)} (loss : wire.Sublist s.queryWire) :
      Step t s .loseQuery { s with queryWire := wire }
  | receiveQuery (q : Occurrence Unit) {nextWire : List (Occurrence Unit)}
      (recv : Remove q s.queryWire nextWire) :
      Step t s (.receiveQuery q)
        { s with
          credits := q.sentAt :: s.credits
          queryWire := nextWire }
  | sendResponse (qid : Nat) (v : Occurrence B) {nextCredits : List Nat}
      (takeCredit : Remove qid s.credits nextCredits)
      (hasLatest : s.latest = some v) :
      Step t s (.sendResponse ⟨t, qid, v.sentAt, v.body⟩)
        { s with
          credits := nextCredits
          respWire := s.respWire ++ [⟨t, qid, v.sentAt, v.body⟩] }
  | loseResponse {wire : List (ResponseOcc B)} (loss : wire.Sublist s.respWire) :
      Step t s .loseResponse { s with respWire := wire }
  | receiveResponse (r : ResponseOcc B) {nextWire : List (ResponseOcc B)}
      (recv : Remove r s.respWire nextWire)
      (below : s.count r.body + 1 ≤ s.old) :
      Step t s (.receiveResponse r)
        { s with
          pending := s.pending - 1
          count := updateCount s.count r.body
          respWire := nextWire }
  | deliverResponse (r : ResponseOcc B) {nextWire : List (ResponseOcc B)}
      (recv : Remove r s.respWire nextWire)
      (exceeds : s.old < s.count r.body + 1) :
      Step t s (.deliverResponse r)
        { s with
          pending := s.pending - 1
          old := s.pending - 1
          count := fun _ => 0
          respWire := nextWire }
  | idle : Step t s .idle s

structure Run (B : Type) [DecidableEq B] where
  state : Nat → State B
  action : Nat → Action B
  start : state 0 = State.empty
  step : ∀ t, Step t (state t) (action t) (state (t + 1))

/-- Fairness assumptions for a query adapter run:
- cofinal query transmissions by the receiver;
- weak fairness for one-for-one sender replies when credits and a virtual send exist;
- per-port physical fair loss on the query and response channels. -/
structure Fair {B : Type} [DecidableEq B] (r : Run B) : Prop where
  queries : Cofinal (fun t => r.action t = .sendQuery)
  responder : ∀ start,
    (∀ t ≥ start, (r.state t).credits ≠ [] ∧ (r.state t).latest.isSome) →
    ∃ t ≥ start, ∃ resp, r.action t = .sendResponse resp
  queryLoss : FairLoss (fun t => r.action t = .sendQuery)
    (fun t q => r.action t = .receiveQuery q)
  responseLoss : FairLoss (fun t => ∃ resp, r.action t = .sendResponse resp)
    (fun t p => ∃ resp, (r.action t).consumedResponse = some resp ∧ resp.toOccurrence = p)

/-! ### Ghost Accounting and Safety Invariants (All Legal Runs) -/

/-- Responses received since the most recent virtual delivery (ghost history). -/
def counted {B : Type} [DecidableEq B] (r : Run B) : Nat → List (ResponseOcc B)
  | 0 => []
  | t + 1 =>
      match r.action t with
      | .receiveResponse resp => resp :: counted r t
      | .deliverResponse _ => []
      | _ => counted r t

/-- Previous virtual output boundary: `0` initially, updated to `t + 1` whenever
a virtual output is delivered at step `t`. -/
def boundary {B : Type} [DecidableEq B] (r : Run B) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      match r.action t with
      | .deliverResponse _ => t + 1
      | _ => boundary r t

/-- All query IDs currently alive in the query wire, sender credits, or response wire. -/
def liveQids {B : Type} (s : State B) : List Nat :=
  s.queryWire.map (·.sentAt) ++ s.credits ++ s.respWire.map (·.queryAt)

/-- All query IDs currently alive or counted since the last delivery boundary. -/
def activeQids {B : Type} [DecidableEq B] (r : Run B) (t : Nat) : List Nat :=
  liveQids (r.state t) ++ (counted r t).map (·.queryAt)

/-- Causal validity of a response occurrence in run `r`. -/
structure ResponseValid {B : Type} [DecidableEq B] (r : Run B) (resp : ResponseOcc B) : Prop where
  query_lt_sent : resp.queryAt < resp.sentAt
  virtual_lt_sent : resp.virtualAt < resp.sentAt
  virtual_send : r.action resp.virtualAt = .virtualSend resp.body
  virtual_max : ∀ v b, v < resp.sentAt → r.action v = .virtualSend b → v ≤ resp.virtualAt

private structure Invariant {B : Type} [DecidableEq B] (r : Run B) (t : Nat) : Prop where
  boundary_le : boundary r t ≤ t
  active_lt : ∀ q ∈ activeQids r t, q < t
  active_nodup : (activeQids r t).Nodup
  live_le_pending : (liveQids (r.state t)).length ≤ (r.state t).pending
  old_bound : ((activeQids r t).filter (fun q => decide (q < boundary r t))).length ≤ (r.state t).old
  count_le_old : ∀ b, (r.state t).count b ≤ (r.state t).old
  count_eq : ∀ b,
    (r.state t).count b = ((counted r t).filter (fun resp => decide (resp.body = b))).length
  latest_valid : ∀ u, (r.state t).latest = some u →
    u.sentAt < t ∧ r.action u.sentAt = .virtualSend u.body
  latest_max : ∀ v b, v < t → r.action v = .virtualSend b →
    ∃ u, (r.state t).latest = some u ∧ v ≤ u.sentAt
  respWire_valid : ∀ resp ∈ (r.state t).respWire, ResponseValid r resp ∧ resp.sentAt < t
  counted_valid : ∀ resp ∈ counted r t, ResponseValid r resp ∧ resp.sentAt < t

private theorem boundary_mono {B : Type} [DecidableEq B] (r : Run B) :
    ∀ {t₁ t₂}, t₁ ≤ t₂ → boundary r t₁ ≤ boundary r t₂ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hle ih =>
      have hstep : boundary r m ≤ boundary r (m + 1) := by
        dsimp only [boundary]
        cases r.action m with
        | deliverResponse _ =>
            have hinv : boundary r m ≤ m := by
              clear ih hle
              induction m with
              | zero => exact Nat.le_refl 0
              | succ k ihk =>
                  dsimp only [boundary]
                  cases r.action k <;> (dsimp only; omega)
            exact Nat.le_trans hinv (Nat.le_succ m)
        | _ => exact Nat.le_refl _
      exact Nat.le_trans ih hstep

private theorem boundary_after_deliver {B : Type} [DecidableEq B] (r : Run B)
    {t₁ t₂ : Nat} {resp : ResponseOcc B}
    (hdel : r.action t₁ = .deliverResponse resp) (hlt : t₁ < t₂) :
    t₁ + 1 ≤ boundary r t₂ := by
  have h1 : boundary r (t₁ + 1) = t₁ + 1 := by simp [boundary, hdel]
  have h2 := boundary_mono r (Nat.succ_le_of_lt hlt)
  exact h1 ▸ h2

private theorem inv_step {B : Type} [DecidableEq B] (r : Run B) (t : Nat)
    {s s' : State B} {a : Action B}
    (hs : r.state t = s) (ha : r.action t = a) (hs' : r.state (t + 1) = s')
    (hstep : Step t s a s') (ih : Invariant r t) :
    Invariant r (t + 1) := by
  have hbound_le : boundary r t ≤ t := ih.boundary_le
  cases hstep with
  | virtualSend b =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      have hlive : liveQids (r.state (t + 1)) = liveQids (r.state t) := by
        simp [liveQids, hs, hs']
      have hact : activeQids r (t + 1) = activeQids r t := by
        simp [activeQids, hlive, hcnt]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [hact] at hq
        exact Nat.lt_succ_of_lt (ih.active_lt q hq)
      · rw [hact]; exact ih.active_nodup
      · rw [hlive, hs']; simpa [hs] using ih.live_le_pending
      · rw [hact, hbnd, hs']; simpa [hs] using ih.old_bound
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        simp only [Option.some.injEq] at hu
        subst hu
        exact ⟨Nat.lt_succ_self t, ha⟩
      · intro v b' hv hact_v
        refine ⟨⟨t, b⟩, by simp [hs'], ?_⟩
        exact Nat.le_of_lt_succ hv
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | sendQuery =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      have hrem : Remove t (activeQids r (t + 1)) (activeQids r t) := by
        have hq : Remove t ((s.queryWire ++ [Occurrence.mk t ()]).map (fun p : Occurrence Unit => p.sentAt)) (s.queryWire.map (·.sentAt)) := by
          simpa [List.map_append] using Remove.here (s.queryWire.map (·.sentAt)) []
        have h1 := hq.append_right s.credits
        have h2 := h1.append_right (s.respWire.map (·.queryAt))
        have h3 := h2.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, hs, hs', hcnt] using h3
      have ht_not : t ∉ activeQids r t := fun hm => Nat.lt_irrefl t (ih.active_lt t hm)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases (hrem.mem_iff q).mp hq with rfl | hold
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (ih.active_lt q hold)
      · exact hrem.nodup_intro ih.active_nodup ht_not
      · have hlp := ih.live_le_pending
        rw [hs] at hlp
        simp only [liveQids, hs', List.map_append, List.length_append, List.length_map,
          List.length_cons, List.length_nil] at hlp ⊢
        omega
      · rw [hbnd]
        have hflen := hrem.filter_length (fun q => decide (q < boundary r t))
        have hfalse : decide (t < boundary r t) = false := by
          simp only [decide_eq_false_iff_not]
          omega
        rw [hfalse] at hflen
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        simp at hflen
        rw [hflen]
        exact hob
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @loseQuery wire loss =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      have hsub_live : (liveQids (r.state (t + 1))).Sublist (liveQids (r.state t)) := by
        rw [hs', hs]
        exact List.Sublist.append
          (List.Sublist.append (List.Sublist.map (·.sentAt) loss) (List.Sublist.refl s.credits))
          (List.Sublist.refl (s.respWire.map (·.queryAt)))
      have hsub_act : (activeQids r (t + 1)).Sublist (activeQids r t) := by
        rw [activeQids, activeQids, hcnt]
        exact List.Sublist.append hsub_live (List.Sublist.refl _)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        exact Nat.lt_succ_of_lt (ih.active_lt q (hsub_act.subset hq))
      · exact ih.active_nodup.sublist hsub_act
      · have hlen := List.Sublist.length_le hsub_live
        have hlp := ih.live_le_pending
        rw [hs] at hlp
        rw [hs']
        dsimp only
        rw [hs, hs'] at hlen
        exact hlen.trans hlp
      · rw [hbnd]
        have hfsub := List.Sublist.filter (fun q => decide (q < boundary r t)) hsub_act
        have hflen := List.Sublist.length_le hfsub
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        omega
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @receiveQuery q nextWire recv =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      let mid := nextWire.map (·.sentAt) ++ s.credits ++ s.respWire.map (·.queryAt) ++
        (counted r t).map (·.queryAt)
      have hrem1 : Remove q.sentAt (activeQids r t) mid := by
        have hq := (recv.map (·.sentAt)).append_right s.credits
        have h2 := hq.append_right (s.respWire.map (·.queryAt))
        have h3 := h2.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs] using h3
      have hrem2 : Remove q.sentAt (activeQids r (t + 1)) mid := by
        have hc : Remove q.sentAt (q.sentAt :: s.credits) s.credits := Remove.here [] s.credits
        have h1 := hc.append_left (nextWire.map (·.sentAt))
        have h2 := h1.append_right (s.respWire.map (·.queryAt))
        have h3 := h2.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs', hcnt] using h3
      obtain ⟨hmid_nd, hq_not_mid⟩ := hrem1.nodup_elim ih.active_nodup
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ activeQids r t := (hrem1.mem_iff x).mpr ((hrem2.mem_iff x).mp hx)
        exact Nat.lt_succ_of_lt (ih.active_lt x hx')
      · exact hrem2.nodup_intro hmid_nd hq_not_mid
      · have hlp := ih.live_le_pending
        have hlen := recv.length
        rw [hs] at hlp
        simp only [liveQids, hs', List.length_append, List.length_map, List.length_cons] at hlp ⊢
        omega
      · rw [hbnd]
        have hf1 := hrem1.filter_length (fun x => decide (x < boundary r t))
        have hf2 := hrem2.filter_length (fun x => decide (x < boundary r t))
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        omega
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @sendResponse qid v nextCredits takeCredit hasLatest =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      let newResp : ResponseOcc B := ⟨t, qid, v.sentAt, v.body⟩
      let mid := s.queryWire.map (·.sentAt) ++ nextCredits ++ s.respWire.map (·.queryAt) ++
        (counted r t).map (·.queryAt)
      have hrem1 : Remove qid (activeQids r t) mid := by
        have h1 := takeCredit.append_left (s.queryWire.map (·.sentAt))
        have h2 := h1.append_right (s.respWire.map (·.queryAt))
        have h3 := h2.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs] using h3
      have hrem2 : Remove qid (activeQids r (t + 1)) mid := by
        have hr : Remove qid ((s.respWire ++ [newResp]).map (·.queryAt)) (s.respWire.map (·.queryAt)) := by
          simpa [List.map_append, newResp] using Remove.here (s.respWire.map (·.queryAt)) []
        have h1 := hr.append_left (s.queryWire.map (·.sentAt) ++ nextCredits)
        have h2 := h1.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs', hcnt, newResp] using h2
      obtain ⟨hmid_nd, hq_not_mid⟩ := hrem1.nodup_elim ih.active_nodup
      have hqid_lt : qid < t := ih.active_lt qid hrem1.mem
      have hv_val := ih.latest_valid v (hs.symm ▸ hasLatest)
      have hnew_valid : ResponseValid r newResp := by
        refine ⟨hqid_lt, hv_val.1, hv_val.2, ?_⟩
        intro v' b' hv' hact_v'
        obtain ⟨u, hu, hle⟩ := ih.latest_max v' b' hv' hact_v'
        rw [hs, hasLatest] at hu
        simp only [Option.some.injEq] at hu
        subst hu
        exact hle
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ activeQids r t := (hrem1.mem_iff x).mpr ((hrem2.mem_iff x).mp hx)
        exact Nat.lt_succ_of_lt (ih.active_lt x hx')
      · exact hrem2.nodup_intro hmid_nd hq_not_mid
      · have hlp := ih.live_le_pending
        have hlen := takeCredit.length
        rw [hs] at hlp
        simp only [liveQids, hs', List.map_append, List.length_append, List.length_map,
          List.length_cons, List.length_nil] at hlp ⊢
        omega
      · rw [hbnd]
        have hf1 := hrem1.filter_length (fun x => decide (x < boundary r t))
        have hf2 := hrem2.filter_length (fun x => decide (x < boundary r t))
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        omega
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v' b' hv' hact_v'
        have hv'' : v' < t := by
          by_contra hge
          have heq : v' = t := by omega
          subst heq
          rw [ha] at hact_v'
          cases hact_v'
        obtain ⟨u, hu, hle⟩ := ih.latest_max v' b' hv'' hact_v'
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        rcases List.mem_append.mp hresp with hold | hnew
        · have hvalid := ih.respWire_valid resp (hs.symm ▸ hold)
          exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
        · have heq : resp = newResp := by simpa [newResp] using hnew
          subst heq
          exact ⟨hnew_valid, Nat.lt_succ_self t⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @loseResponse wire loss =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      have hsub_live : (liveQids (r.state (t + 1))).Sublist (liveQids (r.state t)) := by
        rw [hs', hs]
        exact List.Sublist.append
          (List.Sublist.refl (s.queryWire.map (·.sentAt) ++ s.credits))
          (List.Sublist.map (·.queryAt) loss)
      have hsub_act : (activeQids r (t + 1)).Sublist (activeQids r t) := by
        rw [activeQids, activeQids, hcnt]
        exact List.Sublist.append hsub_live (List.Sublist.refl _)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        exact Nat.lt_succ_of_lt (ih.active_lt q (hsub_act.subset hq))
      · exact ih.active_nodup.sublist hsub_act
      · have hlen := List.Sublist.length_le hsub_live
        have hlp := ih.live_le_pending
        rw [hs] at hlp
        rw [hs']
        dsimp only
        rw [hs, hs'] at hlen
        exact hlen.trans hlp
      · rw [hbnd]
        have hfsub := List.Sublist.filter (fun q => decide (q < boundary r t)) hsub_act
        have hflen := List.Sublist.length_le hfsub
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        omega
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ loss.subset hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @receiveResponse resp nextWire recv below =>
      have hcnt : counted r (t + 1) = resp :: counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      let mid := s.queryWire.map (·.sentAt) ++ s.credits ++ nextWire.map (·.queryAt) ++
        (counted r t).map (·.queryAt)
      have hrem1 : Remove resp.queryAt (activeQids r t) mid := by
        have h1 := (recv.map (·.queryAt)).append_left (s.queryWire.map (·.sentAt) ++ s.credits)
        have h2 := h1.append_right ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs] using h2
      have hrem2 : Remove resp.queryAt (activeQids r (t + 1)) mid := by
        have h := Remove.here (x := resp.queryAt)
          (s.queryWire.map (·.sentAt) ++ s.credits ++ nextWire.map (·.queryAt))
          ((counted r t).map (·.queryAt))
        simpa [activeQids, liveQids, mid, hs', hcnt] using h
      obtain ⟨hmid_nd, hq_not_mid⟩ := hrem1.nodup_elim ih.active_nodup
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ activeQids r t := (hrem1.mem_iff x).mpr ((hrem2.mem_iff x).mp hx)
        exact Nat.lt_succ_of_lt (ih.active_lt x hx')
      · exact hrem2.nodup_intro hmid_nd hq_not_mid
      · have hlp := ih.live_le_pending
        have hlen := recv.length
        rw [hs] at hlp
        simp only [liveQids, hs', List.length_append, List.length_map] at hlp ⊢
        omega
      · rw [hbnd]
        have hf1 := hrem1.filter_length (fun x => decide (x < boundary r t))
        have hf2 := hrem2.filter_length (fun x => decide (x < boundary r t))
        have hob := ih.old_bound
        rw [hs] at hob
        rw [hs']
        dsimp only
        omega
      · intro x
        rw [hs']
        dsimp only [updateCount]
        by_cases hEq : x = resp.body
        · subst hEq
          simpa using below
        · simp only [hEq, ↓reduceIte]
          simpa [hs] using ih.count_le_old x
      · intro x
        rw [hs', hcnt]
        have hce := ih.count_eq x
        rw [hs] at hce
        dsimp only [updateCount, List.filter]
        by_cases hEq : x = resp.body
        · subst hEq
          simp [hce]
        · have hne : resp.body ≠ x := fun h => hEq h.symm
          simp [hEq, hne, hce]
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp' hresp'
        rw [hs'] at hresp'
        have hvalid := ih.respWire_valid resp' (hs.symm ▸ recv.subset hresp')
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp' hresp'
        rw [hcnt] at hresp'
        rcases List.mem_cons.mp hresp' with rfl | htail
        · have hvalid := ih.respWire_valid resp' (hs.symm ▸ recv.mem)
          exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
        · have hvalid := ih.counted_valid resp' htail
          exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
  | @deliverResponse resp nextWire recv _ =>
      have hcnt : counted r (t + 1) = [] := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = t + 1 := by simp [boundary, ha]
      have hsub_live : (liveQids (r.state (t + 1))).Sublist (liveQids (r.state t)) := by
        rw [hs', hs]
        exact List.Sublist.append
          (List.Sublist.refl (s.queryWire.map (·.sentAt) ++ s.credits))
          (List.Sublist.map (·.queryAt) recv.sublist)
      have hsub_act : (activeQids r (t + 1)).Sublist (activeQids r t) := by
        rw [activeQids, activeQids, hcnt]
        exact List.Sublist.append hsub_live (List.nil_sublist _)
      have hlive_le : (liveQids (r.state (t + 1))).length ≤ (r.state (t + 1)).pending := by
        have hlp := ih.live_le_pending
        have hlen := recv.length
        rw [hs] at hlp
        simp only [liveQids, hs', List.length_append, List.length_map] at hlp ⊢
        omega
      refine ⟨by omega, ?_, ?_, hlive_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        exact Nat.lt_succ_of_lt (ih.active_lt q (hsub_act.subset hq))
      · exact ih.active_nodup.sublist hsub_act
      · have hf := List.Sublist.length_le
            (List.filter_sublist (p := fun q => decide (q < boundary r (t + 1)))
              (l := activeQids r (t + 1)))
        have hact_len : (activeQids r (t + 1)).length = (liveQids (r.state (t + 1))).length := by
          simp [activeQids, hcnt]
        have hold_eq : (r.state (t + 1)).old = (r.state (t + 1)).pending := by simp [hs']
        omega
      · intro x; rw [hs']; exact Nat.zero_le _
      · intro x; simp [hs', hcnt]
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp' hresp'
        rw [hs'] at hresp'
        have hvalid := ih.respWire_valid resp' (hs.symm ▸ recv.subset hresp')
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp' hresp'
        rw [hcnt] at hresp'
        cases hresp'
  | idle =>
      have hcnt : counted r (t + 1) = counted r t := by simp [counted, ha]
      have hbnd : boundary r (t + 1) = boundary r t := by simp [boundary, ha]
      have hlive : liveQids (r.state (t + 1)) = liveQids (r.state t) := by
        simp [liveQids, hs, hs']
      have hact : activeQids r (t + 1) = activeQids r t := by
        simp [activeQids, hlive, hcnt]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rw [hact] at hq
        exact Nat.lt_succ_of_lt (ih.active_lt q hq)
      · rw [hact]; exact ih.active_nodup
      · rw [hlive, hs']; simpa [hs] using ih.live_le_pending
      · rw [hact, hbnd, hs']; simpa [hs] using ih.old_bound
      · intro x; rw [hs']; simpa [hs] using ih.count_le_old x
      · intro x; rw [hs', hcnt]; simpa [hs] using ih.count_eq x
      · intro u hu
        rw [hs'] at hu
        have hval := ih.latest_valid u (hs.symm ▸ hu)
        exact ⟨Nat.lt_succ_of_lt hval.1, hval.2⟩
      · intro v b' hv hact_v
        have hv' : v < t := by
          by_contra hge
          have heq : v = t := by omega
          subst heq
          rw [ha] at hact_v
          cases hact_v
        obtain ⟨u, hu, hle⟩ := ih.latest_max v b' hv' hact_v
        exact ⟨u, by simpa [hs', hs] using hu, hle⟩
      · intro resp hresp
        rw [hs'] at hresp
        have hvalid := ih.respWire_valid resp (hs.symm ▸ hresp)
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩
      · intro resp hresp
        rw [hcnt] at hresp
        have hvalid := ih.counted_valid resp hresp
        exact ⟨hvalid.1, Nat.lt_succ_of_lt hvalid.2⟩

private theorem Run.invariant {B : Type} [DecidableEq B] (r : Run B) (t : Nat) :
    Invariant r t := by
  induction t with
  | zero =>
      refine ⟨Nat.le_refl 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q hq
        simp [activeQids, liveQids, counted, r.start, State.empty] at hq
      · simp [activeQids, liveQids, counted, r.start, State.empty]
      · simp [liveQids, r.start, State.empty]
      · simp [activeQids, liveQids, counted, r.start, State.empty]
      · intro b; simp [r.start, State.empty]
      · intro b; simp [counted, r.start, State.empty]
      · intro u hu; simp [r.start, State.empty] at hu
      · intro v _ hv; omega
      · intro resp hresp; simp [r.start, State.empty] at hresp
      · intro resp hresp; simp [counted] at hresp
  | succ t ih =>
      exact inv_step r t rfl rfl rfl (r.step t) ih

private theorem deliver_step_props {B : Type} [DecidableEq B] {t : Nat} {s s' : State B}
    {a : Action B} (hstep : Step t s a s') {resp : ResponseOcc B}
    (ha : a = .deliverResponse resp) :
    resp ∈ s.respWire ∧ s.old < s.count resp.body + 1 := by
  cases hstep with
  | deliverResponse r recv exceeds =>
      cases ha
      exact ⟨recv.mem, exceeds⟩
  | _ => cases ha

/-- **Fresh-query witness theorem (safety on all runs)**: whenever the receiver
delivers `resp.body` at step `t`, among the responses counted for `resp.body`
since the previous delivery boundary, at least one spent a distinct query sent
at or after `boundary r t`, and therefore witnesses a real virtual send sampled
strictly after `boundary r t`. -/
theorem Run.exists_fresh_witness {B : Type} [DecidableEq B] (r : Run B) (t : Nat)
    (resp : ResponseOcc B) (hdel : r.action t = .deliverResponse resp) :
    ∃ w : ResponseOcc B,
      w.body = resp.body ∧
      boundary r t ≤ w.queryAt ∧
      ResponseValid r w ∧
      w.sentAt < t := by
  have inv := r.invariant t
  obtain ⟨hmem_wire, hexceeds⟩ := deliver_step_props (r.step t) hdel
  let L := (resp :: counted r t).filter (fun x => decide (x.body = resp.body))
  have hL_len : L.length = (r.state t).count resp.body + 1 := by
    have hce := inv.count_eq resp.body
    dsimp only [L, List.filter]
    simp [hce]
  have hresp_live : resp.queryAt ∈ liveQids (r.state t) := by
    simp only [liveQids, List.mem_append, List.mem_map]
    exact Or.inr ⟨resp, hmem_wire, rfl⟩
  have hcons_nd : (resp.queryAt :: (counted r t).map (·.queryAt)).Nodup := by
    obtain ⟨_, hcnt_nd, hcross⟩ := List.pairwise_append.mp inv.active_nodup
    refine List.pairwise_cons.mpr ⟨?_, hcnt_nd⟩
    intro q hq
    exact hcross resp.queryAt hresp_live q hq
  have hQ_sub : (L.map (·.queryAt)).Sublist (resp.queryAt :: (counted r t).map (·.queryAt)) := by
    have hfl := List.filter_sublist (p := fun x => decide (x.body = resp.body))
      (l := resp :: counted r t)
    simpa [L] using List.Sublist.map (·.queryAt) hfl
  have hQ_nd : (L.map (·.queryAt)).Nodup := hcons_nd.sublist hQ_sub
  have hexists : ∃ w ∈ L, boundary r t ≤ w.queryAt := by
    by_contra hnone
    have hall_lt : ∀ w ∈ L, w.queryAt < boundary r t := by
      intro w hw
      by_contra hge
      exact hnone ⟨w, hw, Nat.le_of_not_lt hge⟩
    have hsub_old : ∀ q ∈ L.map (·.queryAt),
        q ∈ (activeQids r t).filter (fun q => decide (q < boundary r t)) := by
      intro q hq
      obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp hq
      have hw_mem : w ∈ resp :: counted r t := List.filter_sublist.subset hwL
      have hq_act : w.queryAt ∈ activeQids r t := by
        rcases List.mem_cons.mp hw_mem with rfl | hwc
        · exact List.mem_append.mpr (Or.inl hresp_live)
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hwc, rfl⟩))
      simp [List.mem_filter, hq_act, hall_lt w hwL]
    have hle := List.Nodup.length_le_of_subset hQ_nd hsub_old
    have hob := inv.old_bound
    simp only [List.length_map] at hle
    omega
  obtain ⟨w, hwL, hfresh⟩ := hexists
  have hw_parts : w ∈ resp :: counted r t ∧ w.body = resp.body := by
    exact ⟨(List.mem_filter.mp hwL).1, of_decide_eq_true (List.mem_filter.mp hwL).2⟩
  have hw_valid : ResponseValid r w ∧ w.sentAt < t := by
    rcases List.mem_cons.mp hw_parts.1 with rfl | hwc
    · exact inv.respWire_valid w hmem_wire
    · exact inv.counted_valid w hwc
  exact ⟨w, hw_parts.2, hfresh, hw_valid.1, hw_valid.2⟩

/-- Chosen fresh witness for a delivery step. -/
noncomputable def Run.witness {B : Type} [DecidableEq B] (r : Run B) (t : Nat)
    (resp : ResponseOcc B) (hdel : r.action t = .deliverResponse resp) : ResponseOcc B :=
  Classical.choose (r.exists_fresh_witness t resp hdel)

theorem Run.witness_spec {B : Type} [DecidableEq B] (r : Run B) (t : Nat)
    (resp : ResponseOcc B) (hdel : r.action t = .deliverResponse resp) :
    let w := r.witness t resp hdel
    w.body = resp.body ∧ boundary r t ≤ w.queryAt ∧ ResponseValid r w ∧ w.sentAt < t :=
  Classical.choose_spec (r.exists_fresh_witness t resp hdel)

/-- **Boundary ordering theorem**: the virtual send witnessed by a delivery at
step `t` is no earlier than any virtual send occurring before `boundary r t`. -/
theorem Run.no_earlier_than_boundary {B : Type} [DecidableEq B] (r : Run B)
    {t v : Nat} {resp : ResponseOcc B} {b : B}
    (hdel : r.action t = .deliverResponse resp)
    (hv : v < boundary r t) (hvs : r.action v = .virtualSend b) :
    v ≤ (r.witness t resp hdel).virtualAt := by
  obtain ⟨_, hfresh, hvalid, _⟩ := r.witness_spec t resp hdel
  have hv_lt : v < (r.witness t resp hdel).sentAt :=
    Nat.lt_of_lt_of_le hv (Nat.le_trans hfresh (Nat.le_of_lt hvalid.query_lt_sent))
  exact hvalid.virtual_max v b hv_lt hvs

/-- **Monotonic virtual-send ordering**: for any two deliveries at `t₁ < t₂`,
the witnessed virtual-send timestamp at `t₁` is `≤` that at `t₂`. -/
theorem Run.ordering {B : Type} [DecidableEq B] (r : Run B)
    {t₁ t₂ : Nat} {resp₁ resp₂ : ResponseOcc B}
    (h₁ : r.action t₁ = .deliverResponse resp₁)
    (h₂ : r.action t₂ = .deliverResponse resp₂)
    (hlt : t₁ < t₂) :
    (r.witness t₁ resp₁ h₁).virtualAt ≤ (r.witness t₂ resp₂ h₂).virtualAt := by
  obtain ⟨_, _, hv₁, hs₁⟩ := r.witness_spec t₁ resp₁ h₁
  have hbnd : t₁ + 1 ≤ boundary r t₂ := boundary_after_deliver r h₁ hlt
  have hv_lt : (r.witness t₁ resp₁ h₁).virtualAt < boundary r t₂ := by
    have := hv₁.virtual_lt_sent
    omega
  exact r.no_earlier_than_boundary h₂ hv_lt hv₁.virtual_send

/-! ### Liveness under Finite Body Alphabet and Fair Scheduling -/

private theorem latest_persists {B : Type} [DecidableEq B] (r : Run B)
    {t₀ : Nat} {b : B} (hvs : r.action t₀ = .virtualSend b) :
    ∀ t ≥ t₀ + 1, (r.state t).latest.isSome := by
  intro t ht
  obtain ⟨u, hu, _⟩ := (r.invariant t).latest_max t₀ b (by omega) hvs
  simp [hu]

private theorem credits_step_change {B : Type} [DecidableEq B] {t : Nat} {s s' : State B}
    {a : Action B} (hstep : Step t s a s') :
    (∃ resp, a = .sendResponse resp) ∨
    (∃ q, a = .receiveQuery q ∧ s'.credits = q.sentAt :: s.credits) ∨
    s'.credits = s.credits := by
  cases hstep with
  | sendResponse qid v takeCredit hasLatest =>
      exact Or.inl ⟨⟨t, qid, v.sentAt, v.body⟩, rfl⟩
  | receiveQuery q recv =>
      exact Or.inr (Or.inl ⟨q, rfl, rfl⟩)
  | _ =>
      exact Or.inr (Or.inr rfl)

private theorem cofinal_sendResponse {B : Type} [DecidableEq B] (r : Run B) (fair : Fair r)
    {t₀ : Nat} {b : B} (hvs : r.action t₀ = .virtualSend b) :
    Cofinal (fun t => ∃ resp, r.action t = .sendResponse resp) := by
  intro start
  by_contra hnone
  have hno_resp : ∀ t ≥ start, ¬ ∃ resp, r.action t = .sendResponse resp := by
    intro t ht h
    exact hnone ⟨t, ht, h⟩
  let cut := max start (t₀ + 1)
  obtain ⟨tq, q, htq_ge, _, hrecv⟩ := fair.queryLoss fair.queries cut
  have hstart_tq : start ≤ tq := (le_max_left _ _).trans htq_ge
  have hcred_succ : (r.state (tq + 1)).credits ≠ [] := by
    rcases credits_step_change (r.step tq) with ⟨resp, hsr⟩ | ⟨q', hq', hcs⟩ | hcs
    · rw [hrecv] at hsr; cases hsr
    · rw [hcs]; simp
    · exfalso
      have hstep := r.step tq
      generalize hs : r.state tq = s at hstep
      generalize hs' : r.state (tq + 1) = s' at hstep
      generalize ha : r.action tq = a at hstep
      cases hstep with
      | receiveQuery q'' _ =>
          rw [hs', hs] at hcs
          have hlen := congrArg List.length hcs
          simp at hlen
      | _ => rw [hrecv] at ha; cases ha
  have hcred_persist : ∀ t ≥ tq + 1, (r.state t).credits ≠ [] := by
    intro t ht
    induction ht with
    | refl => exact hcred_succ
    | @step m hm ih =>
        rcases credits_step_change (r.step m) with ⟨resp, hsr⟩ | ⟨q', _, hcs⟩ | hcs
        · exfalso
          exact hno_resp m (hstart_tq.trans ((Nat.le_succ tq).trans hm)) ⟨resp, hsr⟩
        · rw [hcs]; simp
        · rw [hcs]; exact ih
  have henab : ∀ t ≥ tq + 1, (r.state t).credits ≠ [] ∧ (r.state t).latest.isSome := by
    intro t ht
    exact ⟨hcred_persist t ht, latest_persists r hvs t (by omega)⟩
  obtain ⟨ts, hts, resp, hsr⟩ := fair.responder (tq + 1) henab
  exact hno_resp ts (by omega) ⟨resp, hsr⟩

private theorem no_deliver_step_count {B : Type} [DecidableEq B] {t : Nat} {s s' : State B}
    {a : Action B} (hstep : Step t s a s') (hndel : ∀ resp, a ≠ .deliverResponse resp) :
    s'.old = s.old ∧
    ((∃ resp, a = .receiveResponse resp ∧ s'.count = updateCount s.count resp.body) ∨
      s'.count = s.count) := by
  cases hstep with
  | deliverResponse resp _ _ =>
      exact False.elim (hndel resp rfl)
  | receiveResponse resp _ _ =>
      exact ⟨rfl, Or.inl ⟨resp, rfl, rfl⟩⟩
  | _ =>
      exact ⟨rfl, Or.inr rfl⟩

/-- **Liveness theorem**: for any finite body alphabet `B`, once any virtual
send has occurred, a fair query-adapter run produces cofinally many virtual
outputs. -/
theorem Run.cofinal_deliveries {B : Type} [DecidableEq B] [Fintype B]
    (r : Run B) (fair : Fair r) (hvs : ∃ t₀ b, r.action t₀ = .virtualSend b) :
    Cofinal (fun t => ∃ resp, r.action t = .deliverResponse resp) := by
  obtain ⟨t₀, b₀, hvs₀⟩ := hvs
  have hsr : Cofinal (fun t => ∃ resp, r.action t = .sendResponse resp) :=
    cofinal_sendResponse r fair hvs₀
  obtain ⟨univ, huniv_nd, huniv_all⟩ := exists_complete_list B
  intro start
  by_contra hnone
  have hndel : ∀ t ≥ start, ∀ resp, r.action t ≠ .deliverResponse resp := by
    intro t ht resp h
    exact hnone ⟨t, ht, resp, h⟩
  have hold_const : ∀ t ≥ start, (r.state t).old = (r.state start).old := by
    intro t ht
    induction ht with
    | refl => rfl
    | @step m hm ih =>
        have h := (no_deliver_step_count (r.step m) (hndel m hm)).1
        exact h.trans ih
  have hsum_step : ∀ t ≥ start,
      listSum (r.state t).count univ ≤ listSum (r.state (t + 1)).count univ := by
    intro t ht
    rcases (no_deliver_step_count (r.step t) (hndel t ht)).2 with ⟨resp, _, hcnt⟩ | hcnt
    · rw [hcnt]
      have hinc := listSum_update_succ (r.state t).count resp.body huniv_nd (huniv_all resp.body)
      change listSum (fun x => if x = resp.body then (r.state t).count x + 1 else (r.state t).count x) univ ≥ _
      omega
    · rw [hcnt]

  have hsum_mono : ∀ {t₁ t₂}, start ≤ t₁ → t₁ ≤ t₂ →
      listSum (r.state t₁).count univ ≤ listSum (r.state t₂).count univ := by
    intro t₁ t₂ hs hle
    induction hle with
    | refl => exact Nat.le_refl _
    | @step m hm ih =>
        exact Nat.le_trans ih (hsum_step m (Nat.le_trans hs hm))
  have hsum_grow : ∀ k : Nat, ∃ t ≥ start,
      listSum (r.state start).count univ + k ≤ listSum (r.state t).count univ := by
    intro k
    induction k with
    | zero => exact ⟨start, Nat.le_refl start, Nat.le_refl _⟩
    | succ k ih =>
        obtain ⟨t, ht, hge⟩ := ih
        obtain ⟨tc, _, htc_ge, _, resp, hcons, _⟩ := fair.responseLoss hsr t
        have htc_start : start ≤ tc := Nat.le_trans ht htc_ge
        have hrecv : r.action tc = .receiveResponse resp := by
          cases ha : r.action tc with
          | receiveResponse resp' =>
              simp [Action.consumedResponse, ha] at hcons
              subst hcons
              rfl
          | deliverResponse resp' =>
              exact False.elim (hndel tc htc_start resp' ha)
          | _ =>
              simp [Action.consumedResponse, ha] at hcons
        have hstep_inc : listSum (r.state (tc + 1)).count univ =
            listSum (r.state tc).count univ + 1 := by
          have hstep := r.step tc
          generalize hs1 : r.state tc = s at hstep
          generalize hs2 : r.state (tc + 1) = s' at hstep
          generalize ha1 : r.action tc = a at hstep
          cases hstep with
          | receiveResponse resp' _ _ =>
              have hinc := listSum_update_succ s.count resp'.body huniv_nd (huniv_all resp'.body)
              exact hinc
          | _ =>
              rw [hrecv] at ha1
              cases ha1
        have hmono := hsum_mono ht htc_ge
        refine ⟨tc + 1, by omega, by omega⟩
  obtain ⟨t, ht, hbig⟩ := hsum_grow (univ.length * (r.state start).old + 1)
  have hbound : listSum (r.state t).count univ ≤ univ.length * (r.state start).old := by
    rw [← hold_const t ht]
    exact listSum_le_bound (r.state t).count (r.state t).old
      (fun x _ => (r.invariant t).count_le_old x)
  omega

/-! ### Virtual Occurrence Witness and Order-Preserving Virtual Wire Projection -/

/-- Virtual occurrence delivered at step `t`, stamped with its fresh witness's
virtual-send time. -/
noncomputable def Run.deliveredOcc {B : Type} [DecidableEq B] (r : Run B) (t : Nat) :
    Option (Occurrence B) :=
  match h : r.action t with
  | .deliverResponse resp => some ⟨(r.witness t resp h).virtualAt, resp.body⟩
  | _ => none

theorem Run.deliveredOcc_eq_some {B : Type} [DecidableEq B] (r : Run B)
    {t : Nat} {resp : ResponseOcc B} (hdel : r.action t = .deliverResponse resp) :
    r.deliveredOcc t = some ⟨(r.witness t resp hdel).virtualAt, resp.body⟩ := by
  unfold Run.deliveredOcc
  split
  · next resp' h' =>
      rw [hdel] at h'
      cases h'
      rfl
  · next h' =>
      exact False.elim (h' resp hdel)

/-- **Derived virtual FairLoss**: if virtual sends occur cofinally on a fair
query adapter over a finite body alphabet, then virtual deliveries occur for
arbitrarily late virtual-send timestamps. -/
theorem Run.virtual_fairLoss {B : Type} [DecidableEq B] [Fintype B]
    (r : Run B) (fair : Fair r) :
    FairLoss (fun t => ∃ b, r.action t = .virtualSend b)
      (fun t p => r.deliveredOcc t = some p) := by
  intro hvs_cof start
  obtain ⟨t_vs, ht_vs, b, hvs⟩ := hvs_cof start
  have hdel_cof := r.cofinal_deliveries fair ⟨t_vs, b, hvs⟩
  obtain ⟨t₁, ht₁, resp₁, hdel₁⟩ := hdel_cof (t_vs + 1)
  obtain ⟨t₂, ht₂, resp₂, hdel₂⟩ := hdel_cof (t₁ + 1)
  have hbnd : t₁ + 1 ≤ boundary r t₂ := boundary_after_deliver r hdel₁ (by omega)
  have hv_lt : t_vs < boundary r t₂ := by omega
  have hw_ge : t_vs ≤ (r.witness t₂ resp₂ hdel₂).virtualAt :=
    r.no_earlier_than_boundary hdel₂ hv_lt hvs
  exact ⟨t₂, ⟨(r.witness t₂ resp₂ hdel₂).virtualAt, resp₂.body⟩,
    by omega, ht_vs.trans hw_ge, r.deliveredOcc_eq_some hdel₂⟩


/-- Virtual order-preserving wire: appends each virtual send at its send step,
and on each virtual delivery drops the prefix strictly before the witnessed
virtual send while retaining that occurrence at the head. -/
noncomputable def Run.virtualWire {B : Type} [DecidableEq B] (r : Run B) :
    Nat → List (Occurrence B)
  | 0 => []
  | t + 1 =>
      match r.action t with
      | .virtualSend b => r.virtualWire t ++ [⟨t, b⟩]
      | .deliverResponse _ =>
          match r.deliveredOcc t with
          | some p => dropUntilSentAt p.sentAt (r.virtualWire t)
          | none => r.virtualWire t
      | _ => r.virtualWire t

private noncomputable def Run.virtualFloor {B : Type} [DecidableEq B] (r : Run B) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      match r.action t with
      | .deliverResponse _ =>
          match r.deliveredOcc t with
          | some p => p.sentAt
          | none => r.virtualFloor t
      | _ => r.virtualFloor t

private structure WireInv {B : Type} [DecidableEq B] (r : Run B) (t : Nat) : Prop where
  ordered : (r.virtualWire t).Pairwise (fun a b => a.sentAt < b.sentAt)
  valid : ∀ p ∈ r.virtualWire t, p.sentAt < t ∧ r.action p.sentAt = .virtualSend p.body
  complete : ∀ v b, r.virtualFloor t ≤ v → v < t →
    r.action v = .virtualSend b → ⟨v, b⟩ ∈ r.virtualWire t
  floor_prop : boundary r t = 0 ∧ r.virtualFloor t = 0 ∨
    (r.virtualFloor t < boundary r t ∧ ∃ b, r.action (r.virtualFloor t) = .virtualSend b)

private theorem Run.wireInv {B : Type} [DecidableEq B] (r : Run B) (t : Nat) : WireInv r t := by
  induction t with
  | zero =>
      refine ⟨by simp [Run.virtualWire], ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · intro p hp; simp [Run.virtualWire] at hp
      · intro v _ _ hv; omega
  | succ t ih =>
      cases h : r.action t with
      | virtualSend b₀ =>
          have hwire : r.virtualWire (t + 1) = r.virtualWire t ++ [⟨t, b₀⟩] := by
            simp [Run.virtualWire, h]
          have hfl : r.virtualFloor (t + 1) = r.virtualFloor t := by
            simp [Run.virtualFloor, h]
          have hbnd : boundary r (t + 1) = boundary r t := by
            simp [boundary, h]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hwire]
            refine List.pairwise_append.mpr ⟨ih.ordered, by simp, ?_⟩
            intro a ha b hb
            have hb_eq : b = ⟨t, b₀⟩ := by simpa using hb
            subst hb_eq
            exact (ih.valid a ha).1
          · intro p hp
            rw [hwire] at hp
            rcases List.mem_append.mp hp with hold | hnew
            · have hv := ih.valid p hold
              exact ⟨Nat.lt_succ_of_lt hv.1, hv.2⟩
            · have hp_eq : p = ⟨t, b₀⟩ := by simpa using hnew
              subst hp_eq
              exact ⟨Nat.lt_succ_self t, h⟩
          · intro v b hge hv hvs
            rw [hwire]
            rw [hfl] at hge
            by_cases hlt : v < t
            · exact List.mem_append.mpr (Or.inl (ih.complete v b hge hlt hvs))
            · have hv_eq : v = t := by omega
              subst hv_eq
              rw [h] at hvs
              cases hvs
              exact List.mem_append.mpr (Or.inr List.mem_cons_self)
          · rw [hbnd, hfl]; exact ih.floor_prop
      | deliverResponse resp =>
          have hwire : r.virtualWire (t + 1) =
              dropUntilSentAt (r.witness t resp h).virtualAt (r.virtualWire t) := by
            simp [Run.virtualWire, h, r.deliveredOcc_eq_some h]
          have hfl : r.virtualFloor (t + 1) = (r.witness t resp h).virtualAt := by
            simp [Run.virtualFloor, h, r.deliveredOcc_eq_some h]
          have hbnd : boundary r (t + 1) = t + 1 := by
            simp [boundary, h]
          obtain ⟨hw_body, _, hw_valid, hw_sent⟩ := r.witness_spec t resp h
          have hw_ge_floor : r.virtualFloor t ≤ (r.witness t resp h).virtualAt := by
            rcases ih.floor_prop with ⟨_, hfl0⟩ | ⟨hfl_lt, b_fl, hfl_vs⟩
            · omega
            · exact r.no_earlier_than_boundary h hfl_lt hfl_vs
          have hw_vs : r.action (r.witness t resp h).virtualAt = .virtualSend resp.body := by
            rw [← hw_body]; exact hw_valid.virtual_send
          have hw_lt : (r.witness t resp h).virtualAt < t :=
            Nat.lt_trans hw_valid.virtual_lt_sent hw_sent
          let p : Occurrence B := ⟨(r.witness t resp h).virtualAt, resp.body⟩
          have hp_mem : p ∈ r.virtualWire t :=
            ih.complete (r.witness t resp h).virtualAt resp.body hw_ge_floor hw_lt hw_vs
          obtain ⟨i, hi, hdrop⟩ := dropUntilSentAt_spec ih.ordered hp_mem rfl
          have hwire_drop : r.virtualWire (t + 1) = (r.virtualWire t).drop i := by
            rw [hwire, ← hdrop]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hwire_drop]
            exact ih.ordered.sublist (List.drop_sublist i (r.virtualWire t))
          · intro q hq
            rw [hwire_drop] at hq
            have hq_old := (List.drop_sublist i (r.virtualWire t)).subset hq
            have hv := ih.valid q hq_old
            exact ⟨Nat.lt_succ_of_lt hv.1, hv.2⟩
          · intro v b hge hv hvs
            rw [hwire_drop]
            rw [hfl] at hge
            have hv_lt : v < t := by
              by_contra hnot
              have hv_eq : v = t := by omega
              subst hv_eq
              rw [h] at hvs
              cases hvs
            have hq_mem : ⟨v, b⟩ ∈ r.virtualWire t :=
              ih.complete v b (Nat.le_trans hw_ge_floor hge) hv_lt hvs
            exact mem_drop_of_pairwise ih.ordered hi hq_mem hge
          · rw [hbnd, hfl]
            exact Or.inr ⟨by omega, resp.body, hw_vs⟩
      | _ =>
          have hwire : r.virtualWire (t + 1) = r.virtualWire t := by
            simp [Run.virtualWire, h]
          have hfl : r.virtualFloor (t + 1) = r.virtualFloor t := by
            simp [Run.virtualFloor, h]
          have hbnd : boundary r (t + 1) = boundary r t := by
            simp [boundary, h]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hwire]; exact ih.ordered
          · intro p hp
            rw [hwire] at hp
            have hv := ih.valid p hp
            exact ⟨Nat.lt_succ_of_lt hv.1, hv.2⟩
          · intro v b hge hv hvs
            rw [hwire]
            rw [hfl] at hge
            have hv_lt : v < t := by
              by_contra hnot
              have hv_eq : v = t := by omega
              subst hv_eq
              rw [h] at hvs
              cases hvs
            exact ih.complete v b hge hv_lt hvs
          · rw [hbnd, hfl]; exact ih.floor_prop

/-- At every delivery step, the witnessed occurrence is present in `virtualWire t`
at some index `i`, and `virtualWire (t + 1)` drops the prefix before `i` while
retaining that occurrence at the head. -/
theorem Run.virtualWire_deliver {B : Type} [DecidableEq B] (r : Run B)
    {t : Nat} {resp : ResponseOcc B} (hdel : r.action t = .deliverResponse resp) :
    let p : Occurrence B := ⟨(r.witness t resp hdel).virtualAt, resp.body⟩
    ∃ i, (r.virtualWire t)[i]? = some p ∧ (r.virtualWire t).drop i = r.virtualWire (t + 1) := by
  have inv := r.wireInv t
  obtain ⟨hw_body, _, hw_valid, hw_sent⟩ := r.witness_spec t resp hdel
  have hw_ge_floor : r.virtualFloor t ≤ (r.witness t resp hdel).virtualAt := by
    rcases inv.floor_prop with ⟨_, hfl0⟩ | ⟨hfl_lt, _, hfl_vs⟩
    · omega
    · exact r.no_earlier_than_boundary hdel hfl_lt hfl_vs
  have hw_vs : r.action (r.witness t resp hdel).virtualAt = .virtualSend resp.body := by
    rw [← hw_body]; exact hw_valid.virtual_send
  have hw_lt : (r.witness t resp hdel).virtualAt < t :=
    Nat.lt_trans hw_valid.virtual_lt_sent hw_sent
  have hp_mem : ⟨(r.witness t resp hdel).virtualAt, resp.body⟩ ∈ r.virtualWire t :=
    inv.complete (r.witness t resp hdel).virtualAt resp.body hw_ge_floor hw_lt hw_vs
  obtain ⟨i, hi, hdrop⟩ := dropUntilSentAt_spec inv.ordered hp_mem rfl
  refine ⟨i, hi, ?_⟩
  rw [hdrop]
  simp [Run.virtualWire, hdel, r.deliveredOcc_eq_some hdel]
end QueryAdapter

end DistributedAlgorithms.IOA.DataLink.BoundedReordering
