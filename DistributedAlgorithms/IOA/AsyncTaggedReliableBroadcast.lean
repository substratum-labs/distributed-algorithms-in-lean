import DistributedAlgorithms.IOA.SerialFIFO
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic

/-! Tagged reliable broadcast over separate asynchronous FIFO sends.

Each first observation starts a relay, and application delivery waits for
that relay to finish. Queues survive a sender crash. -/

namespace DistributedAlgorithms.IOA.TaggedReliableBroadcast

variable {n : Nat} {M : Type}

/-- The origin chooses a fresh tag using its private counter. -/
abbrev Tag (n : Nat) := Fin n × Nat
abbrev Packet (n : Nat) (M : Type) := Tag n × M
abbrev Port (n : Nat) := Fin n × Fin n

structure State (n : Nat) (M : Type) where
  next : Fin n → Nat
  known : Fin n → Tag n → Option M
  forwarded : Port n → Set (Packet n M)
  delivered : Fin n → Set (Packet n M)
  queue : Port n → List (Packet n M)
  crashed : Set (Fin n)

def State.empty : State n M :=
  ⟨fun _ => 0, fun _ _ => none, fun _ => ∅, fun _ => ∅, fun _ => [], ∅⟩

inductive Action (n : Nat) (M : Type)
  | broadcast (p : Fin n) (m : Packet n M)
  | send (port : Port n) (m : Packet n M)
  | receive (port : Port n) (m : Packet n M)
  | deliver (p : Fin n) (m : Packet n M)
  | crash (p : Fin n)
  | idle

/-- The receive action pops exactly one FIFO head. Duplicate packets leave
the cached value intact. A process may crash between any two relay sends. -/
inductive Step (s : State n M) : Action n M → State n M → Prop
  | broadcast (p : Fin n) (v : M) (live : p ∉ s.crashed) :
      Step s (.broadcast p ((p, s.next p), v))
        { s with
          next := Function.update s.next p (s.next p + 1)
          known := Function.update s.known p
            (Function.update (s.known p) (p, s.next p) (some v)) }
  | send (e : Port n) (m : Packet n M) (live : e.1 ∉ s.crashed)
      (known : s.known e.1 m.1 = some m.2) (fresh : m ∉ s.forwarded e) :
      Step s (.send e m)
        { s with
          forwarded := Function.update s.forwarded e (insert m (s.forwarded e))
          queue := Function.update s.queue e (s.queue e ++ [m]) }
  | receive (e : Port n) (m : Packet n M) (tail : List (Packet n M))
      (live : e.2 ∉ s.crashed) (head : s.queue e = m :: tail) :
      Step s (.receive e m)
        { s with
          known := Function.update s.known e.2
            (Function.update (s.known e.2) m.1 ((s.known e.2 m.1).or (some m.2)))
          queue := Function.update s.queue e tail }
  | deliver (p : Fin n) (m : Packet n M) (live : p ∉ s.crashed)
      (known : s.known p m.1 = some m.2) (fresh : m ∉ s.delivered p)
      (relayed : ∀ q, m ∈ s.forwarded (p, q)) :
      Step s (.deliver p m)
        { s with delivered := Function.update s.delivered p (insert m (s.delivered p)) }
  | crash (p : Fin n) (live : p ∉ s.crashed) :
      Step s (.crash p) { s with crashed := insert p s.crashed }
  | idle : Step s .idle s

/-- Erase all actions except traversals of the selected port. -/
def Action.onPort (e : Port n) : Action n M → Option (SerialFIFO.Port × Packet n M)
  | .send port m => if e = port then some (.send, m) else none
  | .receive port m => if e = port then some (.receive, m) else none
  | _ => none

/-- Each physical port is the Chapter 8 FIFO channel. Other actions stutter
on this port, including either endpoint's crash. -/
theorem Step.project_port {s s' : State n M} {a : Action n M}
    (step : Step s a s') (e : Port n) :
    match a.onPort e with
    | some wire => (SerialFIFO.single (Packet n M)).step (s.queue e) wire (s'.queue e)
    | none => s'.queue e = s.queue e := by
  cases step with
  | send port m _ _ _ =>
    by_cases he : e = port
    · subst port
      simp [Action.onPort, SerialFIFO.single, SerialFIFO.channel]
    · simp [Action.onPort, he]
  | receive port m tail _ head =>
    by_cases he : e = port
    · subst port
      simpa [Action.onPort, SerialFIFO.single, SerialFIFO.channel] using head
    · simp [Action.onPort, he]
  | broadcast | deliver | crash | idle => rfl

structure Run (n : Nat) (M : Type) where
  state : Nat → State n M
  action : Nat → Action n M
  init : state 0 = State.empty
  step : ∀ t, Step (state t) (action t) (state (t + 1))

namespace Run

/-- Crash failures permanently disable local actions and receives. -/
def Correct (r : Run n M) (p : Fin n) : Prop :=
  ∀ t, p ∉ (r.state t).crashed

/-- Weak fairness for relay sends, application delivery, and reception on
each physical channel. The origin's broadcasts are application inputs. -/
structure Fair (r : Run n M) : Prop where
  send : ∀ (e : Port n) (m : Packet n M) (t : Nat), r.Correct e.1 →
    (∀ k ≥ t, (r.state k).known e.1 m.1 = some m.2 ∧ m ∉ (r.state k).forwarded e) →
    ∃ k ≥ t, r.action k = .send e m
  receive : ∀ (e : Port n) (t : Nat), r.Correct e.2 →
    (∀ k ≥ t, (r.state k).queue e ≠ []) →
    ∃ k ≥ t, ∃ m, r.action k = .receive e m
  deliver : ∀ (p : Fin n) (m : Packet n M) (t : Nat), r.Correct p →
    (∀ k ≥ t, (r.state k).known p m.1 = some m.2 ∧
      (∀ q, m ∈ (r.state k).forwarded (p, q)) ∧ m ∉ (r.state k).delivered p) →
    ∃ k ≥ t, r.action k = .deliver p m

private theorem step_next_le {s s' : State n M} {a : Action n M}
    (hs : Step s a s') (p : Fin n) :
    s.next p ≤ s'.next p := by
  cases hs with
  | broadcast q _ _ =>
    by_cases hp : p = q
    · simp [hp, Function.update, Nat.le_succ]
    · simp [hp, Function.update]
  | send => exact Nat.le_refl _
  | receive => exact Nat.le_refl _
  | deliver => exact Nat.le_refl _
  | crash => exact Nat.le_refl _
  | idle => exact Nat.le_refl _

private theorem next_mono (r : Run n M) {s t : Nat} (h : s ≤ t) (p : Fin n) :
    (r.state s).next p ≤ (r.state t).next p := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih => exact Nat.le_trans ih (step_next_le (r.step k) p)

private theorem step_broadcast_tag {s s' : State n M} {p : Fin n} {m : Packet n M}
    (hs : Step s (.broadcast p m) s') :
    m.1 = (p, s.next p) := by
  cases hs
  rfl

private theorem step_broadcast_next {s s' : State n M} {p : Fin n} {m : Packet n M}
    (hs : Step s (.broadcast p m) s') :
    s'.next p = s.next p + 1 := by
  cases hs
  simp [Function.update]

theorem broadcast_tag (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .broadcast p m) :
    m.1 = (p, (r.state t).next p) := by
  have hs := r.step t
  rw [ha] at hs
  exact step_broadcast_tag hs

private theorem broadcast_next_succ (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .broadcast p m) :
    (r.state (t + 1)).next p = (r.state t).next p + 1 := by
  have hs := r.step t
  rw [ha] at hs
  exact step_broadcast_next hs

private theorem broadcast_lt_next (r : Run n M) {j t : Nat} {p : Fin n} {m : Packet n M}
    (hjt : j < t) (ha : r.action j = .broadcast p m) :
    m.1.2 < (r.state t).next m.1.1 := by
  have htag := r.broadcast_tag ha
  have hsucc := r.broadcast_next_succ ha
  have hmono := r.next_mono (show j + 1 ≤ t by omega) p
  rw [htag]
  dsimp only
  omega

private theorem broadcast_time_unique (r : Run n M) {t1 t2 : Nat} {p1 p2 : Fin n} {m1 m2 : Packet n M}
    (ha1 : r.action t1 = .broadcast p1 m1) (ha2 : r.action t2 = .broadcast p2 m2)
    (htag : m1.1 = m2.1) :
    t1 = t2 := by
  by_cases h1 : t1 < t2
  · have hlt := r.broadcast_lt_next h1 ha1
    have h2 := r.broadcast_tag ha2
    rw [htag, h2] at hlt
    dsimp only at hlt
    omega
  · by_cases h2 : t2 < t1
    · have hlt := r.broadcast_lt_next h2 ha2
      have h1' := r.broadcast_tag ha1
      rw [← htag, h1'] at hlt
      dsimp only at hlt
      omega
    · omega

theorem broadcast_unique (r : Run n M) {t1 t2 : Nat} {p1 p2 : Fin n} {m1 m2 : Packet n M}
    (ha1 : r.action t1 = .broadcast p1 m1) (ha2 : r.action t2 = .broadcast p2 m2)
    (htag : m1.1 = m2.1) :
    t1 = t2 ∧ m1 = m2 := by
  have ht := r.broadcast_time_unique ha1 ha2 htag
  refine ⟨ht, ?_⟩
  rw [ht] at ha1
  rw [ha1] at ha2
  injection ha2 with _ hm

private theorem step_provenance
    (r : Run n M) (t : Nat) {a : Action n M} {s' : State n M}
    (ha : r.action t = a) (hs : Step (r.state t) a s')
    (ih_known : ∀ p tag v, (r.state t).known p tag = some v →
      (∃ j < t, r.action j = .broadcast tag.1 (tag, v)) ∧ tag.2 < (r.state t).next tag.1)
    (ih_queue : ∀ e m, m ∈ (r.state t).queue e →
      (∃ j < t, r.action j = .broadcast m.1.1 m) ∧ m.1.2 < (r.state t).next m.1.1) :
    (∀ p tag v, s'.known p tag = some v →
      (∃ j < t + 1, r.action j = .broadcast tag.1 (tag, v)) ∧ tag.2 < s'.next tag.1) ∧
    (∀ e m, m ∈ s'.queue e →
      (∃ j < t + 1, r.action j = .broadcast m.1.1 m) ∧ m.1.2 < s'.next m.1.1) := by
  cases hs with
  | broadcast q w _ =>
    have hnext : ∀ x, (r.state t).next x ≤
        Function.update (r.state t).next q ((r.state t).next q + 1) x := by
      intro x
      by_cases hx : x = q
      · simp [hx, Function.update, Nat.le_succ]
      · simp [hx, Function.update]
    constructor
    · intro p tag v hk
      by_cases hp : p = q
      · by_cases htag : tag = (q, (r.state t).next q)
        · simp [hp, htag, Function.update] at hk
          rw [htag, ← hk]
          refine ⟨⟨t, Nat.lt_succ_self t, ha⟩, ?_⟩
          dsimp only
          simp [Function.update]
        · simp [hp, htag, Function.update] at hk
          have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known q tag v hk
          exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, Nat.lt_of_lt_of_le hlt (hnext tag.1)⟩
      · simp [hp, Function.update] at hk
        have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
        exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, Nat.lt_of_lt_of_le hlt (hnext tag.1)⟩
    · intro e m hm
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, Nat.lt_of_lt_of_le hlt (hnext m.1.1)⟩
  | send e' m' _ hknown _ =>
    constructor
    · intro p tag v hk
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
    · intro e m hm
      by_cases he : e = e'
      · simp [he, Function.update] at hm
        cases hm with
        | inl hm_old =>
          have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e' m hm_old
          exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
        | inr hm_eq =>
          rw [hm_eq]
          have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known e'.1 m'.1 m'.2 hknown
          exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
      · simp [he, Function.update] at hm
        have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
        exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
  | receive e' m' tail _ hhead =>
    constructor
    · intro p tag v hk
      by_cases hp : p = e'.2
      · by_cases htag : tag = m'.1
        · simp [hp, htag, Function.update] at hk
          revert hk
          cases hold : (r.state t).known e'.2 m'.1 with
          | none =>
            intro hk
            simp at hk
            have hmq : m' ∈ (r.state t).queue e' := by
              rw [hhead]
              simp
            have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e' m' hmq
            rw [htag, ← hk]
            exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
          | some w =>
            intro hk
            simp at hk
            rw [hk, ← htag] at hold
            have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known e'.2 tag v hold
            exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
        · simp [hp, htag, Function.update] at hk
          have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known e'.2 tag v hk
          exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
      · simp [hp, Function.update] at hk
        have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
        exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
    · intro e m hm
      by_cases he : e = e'
      · simp [he, Function.update] at hm
        have hmq : m ∈ (r.state t).queue e' := by
          rw [hhead]
          simp [hm]
        have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e' m hmq
        exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
      · simp [he, Function.update] at hm
        have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
        exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
  | deliver =>
    constructor
    · intro p tag v hk
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
    · intro e m hm
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
  | crash =>
    constructor
    · intro p tag v hk
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
    · intro e m hm
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
  | idle =>
    constructor
    · intro p tag v hk
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_known p tag v hk
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩
    · intro e m hm
      have ⟨⟨j, hj, hact⟩, hlt⟩ := ih_queue e m hm
      exact ⟨⟨j, Nat.lt_succ_of_lt hj, hact⟩, hlt⟩

private theorem known_queue_provenance (r : Run n M) (t : Nat) :
    (∀ p tag v, (r.state t).known p tag = some v →
      (∃ j < t, r.action j = .broadcast tag.1 (tag, v)) ∧ tag.2 < (r.state t).next tag.1) ∧
    (∀ e m, m ∈ (r.state t).queue e →
      (∃ j < t, r.action j = .broadcast m.1.1 m) ∧ m.1.2 < (r.state t).next m.1.1) := by
  induction t with
  | zero =>
    rw [r.init]
    constructor
    · intro p tag v hk
      simp [State.empty] at hk
    · intro e m hm
      simp [State.empty] at hm
  | succ t ih =>
    exact step_provenance r t rfl (r.step t) ih.1 ih.2

private theorem known_provenance (r : Run n M) {t : Nat} {p : Fin n} {tag : Tag n} {v : M}
    (hk : (r.state t).known p tag = some v) :
    ∃ j < t, r.action j = .broadcast tag.1 (tag, v) :=
  ((r.known_queue_provenance t).1 p tag v hk).1

private theorem known_lt_next (r : Run n M) {t : Nat} {p : Fin n} {tag : Tag n} {v : M}
    (hk : (r.state t).known p tag = some v) :
    tag.2 < (r.state t).next tag.1 :=
  ((r.known_queue_provenance t).1 p tag v hk).2

private theorem queue_provenance (r : Run n M) {t : Nat} {e : Port n} {m : Packet n M}
    (hm : m ∈ (r.state t).queue e) :
    ∃ j < t, r.action j = .broadcast m.1.1 m :=
  ((r.known_queue_provenance t).2 e m hm).1

private theorem step_known_mono {s s' : State n M} {a : Action n M}
    (hs : Step s a s') {p : Fin n} {tag : Tag n} {v : M}
    (hk : s.known p tag = some v) (hlt : tag.2 < s.next tag.1) :
    s'.known p tag = some v := by
  cases hs with
  | broadcast q _ _ =>
    by_cases hp : p = q
    · by_cases htag : tag = (q, s.next q)
      · rw [htag] at hlt
        dsimp only at hlt
        omega
      · simp [hp, htag, Function.update]
        rw [← hp]
        exact hk
    · simp [hp, Function.update, hk]
  | send => exact hk
  | receive e m _ _ _ =>
    by_cases hp : p = e.2
    · by_cases htag : tag = m.1
      · simp [hp, htag, Function.update]
        rw [← hp, ← htag, hk]
        simp
      · simp [hp, htag, Function.update]
        rw [← hp]
        exact hk
    · simp [hp, Function.update, hk]
  | deliver => exact hk
  | crash => exact hk
  | idle => exact hk

private theorem known_mono (r : Run n M) {s t : Nat} (h : s ≤ t) {p : Fin n} {tag : Tag n} {v : M}
    (hk : (r.state s).known p tag = some v) :
    (r.state t).known p tag = some v := by
  induction t, h using Nat.le_induction with
  | base => exact hk
  | succ k _ ih => exact step_known_mono (r.step k) ih (r.known_lt_next ih)

private theorem step_forwarded_mono {s s' : State n M} {a : Action n M}
    (hs : Step s a s') {e : Port n} {m : Packet n M}
    (hf : m ∈ s.forwarded e) :
    m ∈ s'.forwarded e := by
  cases hs with
  | broadcast => exact hf
  | send e' _ _ _ _ =>
    by_cases he : e = e'
    · rw [he] at hf
      simp [he, Function.update, Set.mem_insert_iff, hf]
    · simp [he, Function.update, hf]
  | receive => exact hf
  | deliver => exact hf
  | crash => exact hf
  | idle => exact hf

private theorem forwarded_mono (r : Run n M) {s t : Nat} (h : s ≤ t) {e : Port n} {m : Packet n M}
    (hf : m ∈ (r.state s).forwarded e) :
    m ∈ (r.state t).forwarded e := by
  induction t, h using Nat.le_induction with
  | base => exact hf
  | succ k _ ih => exact step_forwarded_mono (r.step k) ih

private theorem step_delivered_mono {s s' : State n M} {a : Action n M}
    (hs : Step s a s') {p : Fin n} {m : Packet n M}
    (hd : m ∈ s.delivered p) :
    m ∈ s'.delivered p := by
  cases hs with
  | broadcast => exact hd
  | send => exact hd
  | receive => exact hd
  | deliver p' _ _ _ _ _ =>
    by_cases hp : p = p'
    · rw [hp] at hd
      simp [hp, Function.update, Set.mem_insert_iff, hd]
    · simp [hp, Function.update, hd]
  | crash => exact hd
  | idle => exact hd

private theorem delivered_mono (r : Run n M) {s t : Nat} (h : s ≤ t) {p : Fin n} {m : Packet n M}
    (hd : m ∈ (r.state s).delivered p) :
    m ∈ (r.state t).delivered p := by
  induction t, h using Nat.le_induction with
  | base => exact hd
  | succ k _ ih => exact step_delivered_mono (r.step k) ih

private theorem step_broadcast_known {s s' : State n M} {p : Fin n} {m : Packet n M}
    (hs : Step s (.broadcast p m) s') :
    s'.known p m.1 = some m.2 := by
  cases hs
  simp [Function.update]

private theorem broadcast_known (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .broadcast p m) :
    (r.state (t + 1)).known p m.1 = some m.2 := by
  have hs := r.step t
  rw [ha] at hs
  exact step_broadcast_known hs

private theorem step_send_queued {s s' : State n M} {e : Port n} {m : Packet n M}
    (hs : Step s (.send e m) s') :
    m ∈ s'.queue e := by
  cases hs
  simp [Function.update]

private theorem send_queued (r : Run n M) {t : Nat} {e : Port n} {m : Packet n M}
    (ha : r.action t = .send e m) :
    m ∈ (r.state (t + 1)).queue e := by
  have hs := r.step t
  rw [ha] at hs
  exact step_send_queued hs

private theorem step_send_forwarded {s s' : State n M} {e : Port n} {m : Packet n M}
    (hs : Step s (.send e m) s') :
    m ∈ s'.forwarded e := by
  cases hs
  simp [Function.update, Set.mem_insert_iff]

private theorem send_forwarded (r : Run n M) {t : Nat} {e : Port n} {m : Packet n M}
    (ha : r.action t = .send e m) :
    m ∈ (r.state (t + 1)).forwarded e := by
  have hs := r.step t
  rw [ha] at hs
  exact step_send_forwarded hs

private theorem step_receive_info {s s' : State n M} {e : Port n} {m : Packet n M}
    (hs : Step s (.receive e m) s') :
    m ∈ s.queue e ∧ s'.known e.2 m.1 = (s.known e.2 m.1).or (some m.2) := by
  cases hs
  constructor
  · simp_all
  · simp [Function.update]

private theorem receive_known (r : Run n M) {t : Nat} {e : Port n} {m : Packet n M}
    (ha : r.action t = .receive e m) :
    (r.state (t + 1)).known e.2 m.1 = some m.2 := by
  have hs := r.step t
  rw [ha] at hs
  have ⟨hmq, hupd⟩ := step_receive_info hs
  rw [hupd]
  cases hold : (r.state t).known e.2 m.1 with
  | none => simp
  | some v =>
    have ⟨_, _, ha1⟩ := r.known_provenance hold
    have ⟨_, _, ha2⟩ := r.queue_provenance hmq
    have ⟨_, heq⟩ := r.broadcast_unique ha1 ha2 rfl
    have hv : v = m.2 := congrArg Prod.snd heq
    rw [hv]
    simp

private theorem step_deliver_info {s s' : State n M} {p : Fin n} {m : Packet n M}
    (hs : Step s (.deliver p m) s') :
    s.known p m.1 = some m.2 ∧
    m ∉ s.delivered p ∧
    (∀ q, m ∈ s.forwarded (p, q)) ∧
    m ∈ s'.delivered p := by
  cases hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · assumption
  · assumption
  · assumption
  · simp [Function.update, Set.mem_insert_iff]

private theorem deliver_known (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    (r.state t).known p m.1 = some m.2 := by
  have hs := r.step t
  rw [ha] at hs
  exact (step_deliver_info hs).1

private theorem deliver_fresh (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    m ∉ (r.state t).delivered p := by
  have hs := r.step t
  rw [ha] at hs
  exact (step_deliver_info hs).2.1

theorem deliver_forwarded (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    ∀ q, m ∈ (r.state t).forwarded (p, q) := by
  have hs := r.step t
  rw [ha] at hs
  exact (step_deliver_info hs).2.2.1

private theorem deliver_delivered (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    m ∈ (r.state (t + 1)).delivered p := by
  have hs := r.step t
  rw [ha] at hs
  exact (step_deliver_info hs).2.2.2

theorem deliver_provenance (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (ha : r.action t = .deliver p m) :
    ∃ j < t, r.action j = .broadcast m.1.1 m :=
  r.known_provenance (r.deliver_known ha)

theorem deliver_unique (r : Run n M) {t1 t2 : Nat} {p : Fin n} {m1 m2 : Packet n M}
    (ha1 : r.action t1 = .deliver p m1) (ha2 : r.action t2 = .deliver p m2)
    (htag : m1.1 = m2.1) :
    t1 = t2 ∧ m1 = m2 := by
  have ⟨_, _, hb1⟩ := r.deliver_provenance ha1
  have ⟨_, _, hb2⟩ := r.deliver_provenance ha2
  have hm : m1 = m2 := (r.broadcast_unique hb1 hb2 htag).2
  refine ⟨?_, hm⟩
  by_cases h1 : t1 < t2
  · have hd := r.delivered_mono (Nat.succ_le_of_lt h1) (r.deliver_delivered ha1)
    rw [hm] at hd
    exact False.elim (r.deliver_fresh ha2 hd)
  · by_cases h2 : t2 < t1
    · have hd := r.delivered_mono (Nat.succ_le_of_lt h2) (r.deliver_delivered ha2)
      rw [← hm] at hd
      exact False.elim (r.deliver_fresh ha1 hd)
    · omega

private theorem step_forwarded_history
    (r : Run n M) (t : Nat) {a : Action n M} {s' : State n M}
    (ha : r.action t = a) (hs : Step (r.state t) a s')
    (ih : ∀ e m, m ∈ (r.state t).forwarded e → ∃ j < t, r.action j = .send e m) :
    ∀ e m, m ∈ s'.forwarded e → ∃ j < t + 1, r.action j = .send e m := by
  have carry e m (h : m ∈ (r.state t).forwarded e) :
      ∃ j < t + 1, r.action j = .send e m := by
    obtain ⟨j, hj, hact⟩ := ih e m h
    exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩
  cases hs with
  | broadcast | receive | deliver | crash | idle => exact carry
  | send e' m' _ _ _ =>
    intro e m hf
    by_cases he : e = e'
    · simp [he, Function.update, Set.mem_insert_iff] at hf
      cases hf with
      | inl hm =>
        rw [he, hm]
        exact ⟨t, Nat.lt_succ_self t, ha⟩
      | inr hf_old =>
        have ⟨j, hj, hact⟩ := ih e' m hf_old
        rw [he]
        exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩
    · simp [he, Function.update] at hf
      have ⟨j, hj, hact⟩ := ih e m hf
      exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩

private theorem forwarded_history (r : Run n M) {t : Nat} {e : Port n} {m : Packet n M}
    (hf : m ∈ (r.state t).forwarded e) :
    ∃ j < t, r.action j = .send e m := by
  suffices h : ∀ e m, m ∈ (r.state t).forwarded e → ∃ j < t, r.action j = .send e m from
    h e m hf
  clear hf
  induction t with
  | zero =>
    rw [r.init]
    intro e m hf
    simp [State.empty] at hf
  | succ t ih =>
    exact step_forwarded_history r t rfl (r.step t) ih

private theorem step_delivered_history
    (r : Run n M) (t : Nat) {a : Action n M} {s' : State n M}
    (ha : r.action t = a) (hs : Step (r.state t) a s')
    (ih : ∀ p m, m ∈ (r.state t).delivered p → ∃ j < t, r.action j = .deliver p m) :
    ∀ p m, m ∈ s'.delivered p → ∃ j < t + 1, r.action j = .deliver p m := by
  have carry p m (h : m ∈ (r.state t).delivered p) :
      ∃ j < t + 1, r.action j = .deliver p m := by
    obtain ⟨j, hj, hact⟩ := ih p m h
    exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩
  cases hs with
  | broadcast | send | receive | crash | idle => exact carry
  | deliver p' m' _ _ _ _ =>
    intro p m hd
    by_cases hp : p = p'
    · simp [hp, Function.update, Set.mem_insert_iff] at hd
      cases hd with
      | inl hm =>
        rw [hp, hm]
        exact ⟨t, Nat.lt_succ_self t, ha⟩
      | inr hd_old =>
        have ⟨j, hj, hact⟩ := ih p' m hd_old
        rw [hp]
        exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩
    · simp [hp, Function.update] at hd
      have ⟨j, hj, hact⟩ := ih p m hd
      exact ⟨j, Nat.lt_succ_of_lt hj, hact⟩

private theorem delivered_history (r : Run n M) {t : Nat} {p : Fin n} {m : Packet n M}
    (hd : m ∈ (r.state t).delivered p) :
    ∃ j < t, r.action j = .deliver p m := by
  suffices h : ∀ p m, m ∈ (r.state t).delivered p → ∃ j < t, r.action j = .deliver p m from
    h p m hd
  clear hd
  induction t with
  | zero =>
    rw [r.init]
    intro p m hd
    simp [State.empty] at hd
  | succ t ih =>
    exact step_delivered_history r t rfl (r.step t) ih

private theorem queue_step_of_no_receive {s s' : State n M} {a : Action n M}
    (hs : Step s a s') (e : Port n) (h : ¬ ∃ m, a = .receive e m) :
    ∃ added, s'.queue e = s.queue e ++ added := by
  cases hs with
  | broadcast => exact ⟨[], by simp⟩
  | send port m _ _ _ =>
    by_cases he : e = port
    · subst port
      exact ⟨[m], by simp⟩
    · exact ⟨[], by simp [Function.update_of_ne he]⟩
  | receive port m _ _ _ =>
    have he : e ≠ port := by
      rintro rfl
      exact h ⟨m, rfl⟩
    exact ⟨[], by simp [Function.update_of_ne he]⟩
  | deliver => exact ⟨[], by simp⟩
  | crash => exact ⟨[], by simp⟩
  | idle => exact ⟨[], by simp⟩

private theorem queue_extension (r : Run n M) (e : Port n) {s t : Nat}
    (hst : s ≤ t)
    (h : ∀ k, s ≤ k → k < t → ¬ ∃ m, r.action k = .receive e m) :
    ∃ added, (r.state t).queue e = (r.state s).queue e ++ added := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k hsk ih =>
    obtain ⟨added, pre⟩ := ih fun j hj hjk => h j hj (by omega)
    obtain ⟨more, last⟩ := queue_step_of_no_receive (r.step k) e (h k hsk (by omega))
    exact ⟨added ++ more, by rw [last, pre, List.append_assoc]⟩

private theorem receive_queue {s s' : State n M} {e : Port n} {m : Packet n M}
    (hs : Step s (.receive e m) s') : s.queue e = m :: s'.queue e := by
  cases hs with
  | receive _ _ _ _ head => simpa using head

private theorem exists_receive (r : Run n M) (hfair : r.Fair) (e : Port n)
    (hq : r.Correct e.2) {t : Nat} (pending : (r.state t).queue e ≠ []) :
    ∃ k ≥ t, ∃ m, r.action k = .receive e m := by
  by_contra h
  apply h
  apply hfair.receive e t hq
  intro k hk
  obtain ⟨added, he⟩ := queue_extension r e hk (by
    intro j hj _ hm
    exact h ⟨j, hj, hm⟩)
  simp [he, pending]

/-- Channel fairness serves each particular FIFO occurrence in finitely many
steps. Later sends append behind the occurrence and cannot increase its rank. -/
theorem eventually_receive (r : Run n M) (hfair : r.Fair) (e : Port n)
    (hq : r.Correct e.2) {t : Nat} {m : Packet n M}
    (pending : m ∈ (r.state t).queue e) :
    ∃ k ≥ t, r.action k = .receive e m := by
  classical
  obtain ⟨before, after, queue⟩ := List.append_of_mem pending
  suffices aux : ∀ (rank : Nat) (t : Nat) (before after : List (Packet n M)),
      before.length = rank → (r.state t).queue e = before ++ m :: after →
      ∃ k ≥ t, r.action k = .receive e m by
    exact aux before.length t before after rfl queue
  intro rank
  induction rank using Nat.strong_induction_on with
  | ind rank ih =>
    intro t before after hlen hqueue
    have someReceive := exists_receive r hfair e hq (t := t) (by simp [hqueue])
    let first := Nat.find someReceive
    obtain ⟨hf, x, hx⟩ := Nat.find_spec someReceive
    obtain ⟨added, hadded⟩ := queue_extension r e (t := first) hf (by
      intro j hj hjf hm
      exact (Nat.find_min someReceive hjf) ⟨hj, hm⟩)
    have hpop := receive_queue (hx ▸ r.step first)
    rw [hqueue, List.append_assoc] at hadded
    cases before with
    | nil =>
      have hx' : m = x := by simpa [hadded] using congrArg List.head? hpop
      exact ⟨first, hf, hx' ▸ hx⟩
    | cons y rest =>
      have tail : (r.state (first + 1)).queue e = rest ++ m :: (after ++ added) := by
        have h := List.cons.inj (hadded.symm.trans hpop)
        exact h.2.symm
      obtain ⟨k, hk, hm⟩ := ih rest.length (by simp at hlen; omega)
        (first + 1) rest (after ++ added) rfl tail
      exact ⟨k, by omega, hm⟩

private theorem eventually_send (r : Run n M) (fair : r.Fair)
    (e : Port n) (m : Packet n M) (t : Nat) (correct : r.Correct e.1)
    (known : (r.state t).known e.1 m.1 = some m.2) :
    ∃ k, r.action k = .send e m := by
  by_contra absent
  obtain ⟨k, _, hk⟩ := fair.send e m t correct (by
    intro k htk
    refine ⟨r.known_mono htk known, ?_⟩
    intro sent
    obtain ⟨j, _, hj⟩ := r.forwarded_history sent
    exact absent ⟨j, hj⟩)
  exact absent ⟨k, hk⟩

private theorem known_of_sent (r : Run n M) (fair : r.Fair)
    (e : Port n) (m : Packet n M) (correct : r.Correct e.2)
    (sent : ∃ k, r.action k = .send e m) :
    ∃ t, (r.state t).known e.2 m.1 = some m.2 := by
  obtain ⟨k, hk⟩ := sent
  obtain ⟨j, _, hj⟩ := r.eventually_receive fair e correct (r.send_queued hk)
  exact ⟨j + 1, r.receive_known hj⟩

private theorem eventually_deliver_of_known (r : Run n M) (fair : r.Fair)
    (p : Fin n) (m : Packet n M) (correct : r.Correct p)
    (learned : ∃ t, (r.state t).known p m.1 = some m.2) :
    ∃ k, r.action k = .deliver p m := by
  classical
  obtain ⟨t, known⟩ := learned
  have hs : ∀ q : Fin n, ∃ k, r.action k = .send (p, q) m :=
    fun q => r.eventually_send fair (p, q) m t correct known
  choose sendTime sent using hs
  let bound := max t (Finset.univ.sup fun q => sendTime q + 1)
  by_contra absent
  obtain ⟨k, _, delivered⟩ := fair.deliver p m bound correct (by
    intro k hk
    refine ⟨r.known_mono ((le_max_left ..).trans hk) known, ?_, ?_⟩
    · intro q
      have hq : sendTime q + 1 ≤ bound :=
        (Finset.le_sup (f := fun q => sendTime q + 1) (Finset.mem_univ q)).trans
          (le_max_right ..)
      exact r.forwarded_mono (hq.trans hk) (r.send_forwarded (sent q))
    · intro delivered
      obtain ⟨j, _, hj⟩ := r.delivered_history delivered
      exact absent ⟨j, hj⟩)
  exact absent ⟨k, delivered⟩

/-- A correct origin initiates propagation to every correct recipient. -/
theorem deliver_of_correct_origin (r : Run n M) (fair : r.Fair)
    {p q : Fin n} {m : Packet n M} {t : Nat}
    (origin : r.Correct p) (recipient : r.Correct q)
    (issued : r.action t = .broadcast p m) :
    ∃ k, r.action k = .deliver q m :=
  r.eventually_deliver_of_known fair q m recipient
    (r.known_of_sent fair (p, q) m recipient
      (r.eventually_send fair (p, q) m (t + 1) origin (r.broadcast_known issued)))

/-- Delivery by any process guarantees delivery by every correct process,
even when the delivering process crashes immediately afterward. -/
theorem deliver_of_delivery (r : Run n M) (fair : r.Fair)
    {p q : Fin n} {m : Packet n M} {t : Nat}
    (recipient : r.Correct q) (delivered : r.action t = .deliver p m) :
    ∃ k, r.action k = .deliver q m := by
  obtain ⟨j, _, sent⟩ := r.forwarded_history (r.deliver_forwarded delivered q)
  exact r.eventually_deliver_of_known fair q m recipient
    (r.known_of_sent fair (p, q) m recipient ⟨j, sent⟩)

/-- Contract of the application-visible broadcast and delivery events.
Progress may be satisfied by a delivery that has already happened, as in
agreement triggered by a later delivery at another process. -/
structure ReliableBroadcast (r : Run n M) : Prop where
  prior_broadcast : ∀ {p : Fin n} {m : Packet n M} {t : Nat},
    r.action t = .deliver p m → ∃ j < t, r.action j = .broadcast m.1.1 m
  at_most_once : ∀ {p : Fin n} {m m' : Packet n M} {t u : Nat},
    r.action t = .deliver p m → r.action u = .deliver p m' → m.1 = m'.1 → t = u ∧ m = m'
  validity : ∀ {p q : Fin n} {m : Packet n M} {t : Nat},
    r.Correct p → r.Correct q → r.action t = .broadcast p m →
      ∃ k, r.action k = .deliver q m
  uniform_agreement : ∀ {p q : Fin n} {m : Packet n M} {t : Nat},
    r.Correct q → r.action t = .deliver p m → ∃ k, r.action k = .deliver q m

/-- Separate FIFO sends implement tagged reliable broadcast, with no majority
requirement. The sending or delivering process may subsequently crash. -/
theorem reliable_broadcast (r : Run n M) (fair : r.Fair) : r.ReliableBroadcast where
  prior_broadcast := r.deliver_provenance
  at_most_once := r.deliver_unique
  validity := r.deliver_of_correct_origin fair
  uniform_agreement := r.deliver_of_delivery fair

end Run
end DistributedAlgorithms.IOA.TaggedReliableBroadcast
