import DistributedAlgorithms.IOA.AsyncCrashFLP
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# One-stop binary consensus impossibility with synchronous processes and reliable FIFO channels

This module proves the §25.6.1 impossibility of 1-stop (`f = 1`, `n ≥ 2`) binary
consensus for arbitrary deterministic local protocols with synchronous process
steps and reliable asynchronous directed FIFO channels.

## Architecture and attribution

* **Independent synchronous semantics (`SyncProtocol`, `SyncExecution`)**:
  All processes start at real time `0` with binary inputs. Each live process
  executes its `k`-th deterministic step at real time `k + 1`, receiving a
  finite ordered inbox and emitting a finite outgoing list and optional binary
  decision. At most one process permanently stops at a tick boundary (`stopAfter`).
  Directed FIFO channels deliver every sent occurrence strictly after its sender
  step (`sendStep < deliverStep`), preserving per-wire FIFO order and eventual
  delivery—even when deliveries continue to a stopped receiver whose local steps
  and decisions have ceased.
* **Welch logical-clock simulation with cumulative-log FIFO transport**:
  Following Jennifer Lundelius Welch (*Simulating Synchronous Processors*), each
  physical step of the asynchronous FLP machine advances the simulated logical
  clock by one. To retain per-wire FIFO order over unordered asynchronous
  `CrashFLP` channels without assuming a FIFO asynchronous FLP theorem, each
  sender attaches its cumulative per-destination step-tagged outgoing log to
  physical carrier packets. Each receiver retains the longest received snapshot
  per sender (a higher snapshot subsumes any late lower snapshot) and releases
  the unseen eligible prefix whose sender-step tags lie strictly below the
  receiver's current logical step.
* **Reduction to `CrashFLP.Protocol.asynchronous_crash_flp`**:
  Every admissible asynchronous execution induces a verified `SyncExecution`.
  Uniform agreement (including pre-crash decisions) and unanimity plus
  correct-process termination lift via admissible extensions of finite reachable
  prefixes to `CrashFLP.Protocol.PartialCorrect`. Applying the unordered FLP
  impossibility theorem yields a 1-stop `SyncExecution` in which no process ever
  decides, establishing the impossibility result (Dolev–Dwork–Stockmeyer,
  Theorem 10).
-/

namespace DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus

open DistributedAlgorithms.IOA

/-! ## 1. Independent synchronous-processor + reliable asynchronous FIFO semantics -/

/-- A logical payload tagged with the sender's 0-based logical step index. -/
abbrev TaggedMsg (M : Type) := Nat × M

/-- Output of one deterministic local step at a synchronous process. -/
structure SyncResult (n : Nat) (M S : Type) where
  localState : S
  sends : List (Fin n × M)
  decision : Option Bool

/-- An arbitrary deterministic local protocol with accessible logical tick
(0-based step count `k`, executing at real time `k + 1`), ordered delivered
inbox, local state, finite outgoing list, and optional binary decision. -/
structure SyncProtocol (n : Nat) (M S : Type) where
  init : Fin n → Bool → S
  transition : Fin n → Nat → S → List (Fin n × M) → SyncResult n M S

/-- `Live stopAfter p k` holds when process `p` takes its `k`-th step (at real
time `k + 1`). If `stopAfter p = some L`, then `p` permanently stops at tick
boundary `L` (after completing steps `0, ..., L - 1`). -/
def Live {n : Nat} (stopAfter : Fin n → Option Nat) (p : Fin n) (k : Nat) : Prop :=
  match stopAfter p with
  | none => True
  | some L => k < L

/-- At most one process permanently stops at a tick boundary. -/
def SyncOneStop {n : Nat} (stopAfter : Fin n → Option Nat) : Prop :=
  ∃ omitted : Option (Fin n), ∀ p, some p ≠ omitted → stopAfter p = none

/-- Filter outgoing sends emitted at step `stepIdx` for destination `p`, preserving
intra-step send order and tagging each occurrence with `stepIdx`. -/
def filterFor {n : Nat} {M : Type} (p : Fin n) (stepIdx : Nat)
    (sends : List (Fin n × M)) : List (TaggedMsg M) :=
  sends.filterMap fun msg => if msg.1 = p then some (stepIdx, msg.2) else none

/-- Project an ordered delivered inbox onto messages arriving from sender `q`. -/
def projWire {n : Nat} {M : Type} (q : Fin n) (inbox : List (Fin n × M)) : List M :=
  inbox.filterMap fun msg => if msg.1 = q then some msg.2 else none

/-- Local state of process `p` immediately before step `k` (real time `k + 1`).
At `k = 0` (real time `0`), this is `P.init p (inputs p)`. -/
def syncState {n : Nat} {M S : Type} (P : SyncProtocol n M S) (inputs : Fin n → Bool)
    (arrivals : Fin n → Nat → List (Fin n × M)) (p : Fin n) : Nat → S
  | 0 => P.init p (inputs p)
  | k + 1 => (P.transition p k (syncState P inputs arrivals p k) (arrivals p k)).localState

/-- Outgoing message list produced by `p` at step `k` (real time `k + 1`); empty
once `p` has stopped. -/
def syncStepSends {n : Nat} {M S : Type} (P : SyncProtocol n M S) (inputs : Fin n → Bool)
    (stopAfter : Fin n → Option Nat) (arrivals : Fin n → Nat → List (Fin n × M))
    (p : Fin n) (k : Nat) : List (Fin n × M) :=
  match stopAfter p with
  | none => (P.transition p k (syncState P inputs arrivals p k) (arrivals p k)).sends
  | some L =>
    if k < L then
      (P.transition p k (syncState P inputs arrivals p k) (arrivals p k)).sends
    else
      []

/-- Decision emitted by `p` at step `k` (real time `k + 1`); `none` once `p` has
stopped. -/
def syncStepDecision {n : Nat} {M S : Type} (P : SyncProtocol n M S) (inputs : Fin n → Bool)
    (stopAfter : Fin n → Option Nat) (arrivals : Fin n → Nat → List (Fin n × M))
    (p : Fin n) (k : Nat) : Option Bool :=
  match stopAfter p with
  | none => (P.transition p k (syncState P inputs arrivals p k) (arrivals p k)).decision
  | some L =>
    if k < L then
      (P.transition p k (syncState P inputs arrivals p k) (arrivals p k)).decision
    else
      none

/-- Messages sent on directed wire `q → p` at sender step `k` (real time `k + 1`). -/
def sentOnWireAt {n : Nat} {M S : Type} (P : SyncProtocol n M S) (inputs : Fin n → Bool)
    (stopAfter : Fin n → Option Nat) (arrivals : Fin n → Nat → List (Fin n × M))
    (q p : Fin n) (k : Nat) : List (TaggedMsg M) :=
  filterFor p k (syncStepSends P inputs stopAfter arrivals q k)

/-- Cumulative ordered sequence of tagged messages sent on directed wire `q → p`
during steps `0, ..., t - 1` (real times `1, ..., t`). -/
def sentOnWirePrefix {n : Nat} {M S : Type} (P : SyncProtocol n M S) (inputs : Fin n → Bool)
    (stopAfter : Fin n → Option Nat) (arrivals : Fin n → Nat → List (Fin n × M))
    (q p : Fin n) : Nat → List (TaggedMsg M)
  | 0 => []
  | t + 1 =>
    sentOnWirePrefix P inputs stopAfter arrivals q p t ++
      sentOnWireAt P inputs stopAfter arrivals q p t

/-- Cumulative ordered sequence of payloads delivered on directed wire `q → p`
during ticks `0, ..., t - 1` (real times `1, ..., t`). Channel deliveries may
continue after a stopped receiver ceases taking local steps. -/
def deliveredOnWirePrefix {n : Nat} {M : Type}
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) : Nat → List M
  | 0 => []
  | t + 1 => deliveredOnWirePrefix arrivals q p t ++ projWire q (arrivals p t)

/-- An independent admissible execution of `P` with synchronous process steps,
at most one permanent stop at a tick boundary, and reliable asynchronous directed
FIFO channels. Step `k` of every live process occurs at real time `k + 1`. -/
structure SyncExecution {n : Nat} {M S : Type} (P : SyncProtocol n M S) where
  inputs : Fin n → Bool
  stopAfter : Fin n → Option Nat
  arrivals : Fin n → Nat → List (Fin n × M)
  oneStop : SyncOneStop stopAfter
  /-- Directed FIFO + strict causality: everything delivered on wire `q → p` by
  real time `k + 1` is a prefix of what was sent on `q → p` strictly before real
  time `k + 1` (steps `< k`). -/
  causalFIFO : ∀ q p k,
    deliveredOnWirePrefix arrivals q p (k + 1) <+:
      (sentOnWirePrefix P inputs stopAfter arrivals q p k).map Prod.snd
  /-- Reliability: every message sent on directed wire `q → p` is eventually
  delivered, including after a stopped target ceases taking local steps. -/
  eventualDelivery : ∀ q p t,
    ∃ u, (sentOnWirePrefix P inputs stopAfter arrivals q p t).length ≤
      (deliveredOnWirePrefix arrivals q p u).length

/-- Uniform agreement across all processes, including pre-crash decisions. -/
def SyncUniformAgreement {n : Nat} {M S : Type} (P : SyncProtocol n M S) : Prop :=
  ∀ (E : SyncExecution P) (p₁ p₂ : Fin n) (k₁ k₂ : Nat) (b₁ b₂ : Bool),
    syncStepDecision P E.inputs E.stopAfter E.arrivals p₁ k₁ = some b₁ →
    syncStepDecision P E.inputs E.stopAfter E.arrivals p₂ k₂ = some b₂ →
    b₁ = b₂

/-- Unanimity (validity), including pre-crash decisions. -/
def SyncUnanimity {n : Nat} {M S : Type} (P : SyncProtocol n M S) : Prop :=
  ∀ (E : SyncExecution P) (b : Bool),
    (∀ p, E.inputs p = b) →
    ∀ (p : Fin n) (k : Nat) (b' : Bool),
      syncStepDecision P E.inputs E.stopAfter E.arrivals p k = some b' →
      b' = b

/-- Every correct (non-stopping) process eventually decides. -/
def SyncTermination {n : Nat} {M S : Type} (P : SyncProtocol n M S) : Prop :=
  ∀ (E : SyncExecution P) (p : Fin n),
    E.stopAfter p = none →
    ∃ k b, syncStepDecision P E.inputs E.stopAfter E.arrivals p k = some b

/-- A protocol solves 1-stop binary consensus under synchronous process steps
and reliable asynchronous directed FIFO channels. -/
structure SolvesSyncFIFOConsensus {n : Nat} {M S : Type} (P : SyncProtocol n M S) : Prop where
  agreement : SyncUniformAgreement P
  unanimity : SyncUnanimity P
  termination : SyncTermination P

/-! ## 2. Elementary list, prefix, `takeWhile`, and wire helpers -/

private theorem prefix_refl {α : Type*} (l : List α) : l <+: l :=
  ⟨[], List.append_nil l⟩

private theorem prefix_trans {α : Type*} {a b c : List α}
    (hab : a <+: b) (hbc : b <+: c) : a <+: c := by
  rcases hab with ⟨t₁, rfl⟩
  rcases hbc with ⟨t₂, rfl⟩
  exact ⟨t₁ ++ t₂, by rw [List.append_assoc]⟩

private theorem prefix_append_right {α : Type*} (a b : List α) : a <+: a ++ b :=
  ⟨b, rfl⟩

private theorem prefix_length_le {α : Type*} {a b : List α} (h : a <+: b) :
    a.length ≤ b.length := by
  rcases h with ⟨t, rfl⟩
  simp

private theorem prefix_map {α β : Type*} (f : α → β) {a b : List α} (h : a <+: b) :
    a.map f <+: b.map f := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.map f, by simp⟩

private theorem prefix_getElem?_eq {α : Type*} {a b : List α} (h : a <+: b)
    {i : Nat} (hi : i < a.length) : b[i]? = a[i]? := by
  rcases h with ⟨t, rfl⟩
  exact List.getElem?_append_left hi

private theorem take_append_left_eq {α : Type*} :
    ∀ (a t : List α) (k : Nat), k ≤ a.length → (a ++ t).take k = a.take k
  | _, _, 0, _ => rfl
  | [], _, _ + 1, hk => by simp at hk
  | x :: xs, t, k + 1, hk =>
    congrArg (x :: ·) (take_append_left_eq xs t k (Nat.le_of_succ_le_succ hk))

private theorem take_length_of_prefix {α : Type*} {a b : List α} (h : a <+: b) :
    b.take a.length = a := by
  rcases h with ⟨t, rfl⟩
  rw [take_append_left_eq a t a.length (Nat.le_refl _), List.take_length]

private theorem prefix_take_of_le {α : Type*} {a b : List α} (h : a <+: b)
    {k : Nat} (hk : k ≤ a.length) : b.take k = a.take k := by
  rcases h with ⟨t, rfl⟩
  exact take_append_left_eq a t k hk

private theorem prefix_of_prefix_of_length_le {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rcases ha with ⟨ta, hta⟩
  rcases hb with ⟨tb, htb⟩
  have h1 : c.take a.length = a := by
    rw [← hta, take_append_left_eq a ta a.length (Nat.le_refl _), List.take_length]
  have h2 : c.take a.length = b.take a.length := by
    rw [← htb, take_append_left_eq b tb a.length hlen]
  rw [← h1, h2]
  exact ⟨b.drop a.length, List.take_append_drop a.length b⟩

private theorem drop_append_self {α : Type*} :
    ∀ (a t : List α), (a ++ t).drop a.length = t
  | [], _ => rfl
  | _ :: xs, t => drop_append_self xs t

private theorem append_drop_of_prefix {α : Type*} {a b : List α} (h : a <+: b) :
    a ++ b.drop a.length = b := by
  rcases h with ⟨t, rfl⟩
  rw [drop_append_self]

private theorem getElem?_append_right_eq {α : Type*} :
    ∀ (xs ys : List α) (j : Nat), (xs ++ ys)[xs.length + j]? = ys[j]?
  | [], ys, j => by simp
  | _ :: xs, ys, j => by
    rw [List.length_cons, Nat.succ_add]
    exact getElem?_append_right_eq xs ys j

private theorem getElem?_append_cases {α : Type*} {xs ys : List α} {i : Nat} {a : α}
    (h : (xs ++ ys)[i]? = some a) :
    xs[i]? = some a ∨ ys[i - xs.length]? = some a := by
  by_cases hi : i < xs.length
  · left
    rwa [List.getElem?_append_left hi] at h
  · right
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [getElem?_append_right_eq] at h
    have hsub : xs.length + j - xs.length = j := by omega
    rwa [hsub]

private theorem takeWhile_prefix {α : Type*} (p : α → Bool) :
    ∀ xs : List α, xs.takeWhile p <+: xs
  | [] => ⟨[], rfl⟩
  | a :: xs => by
    dsimp [List.takeWhile]
    split
    · rcases takeWhile_prefix p xs with ⟨t, ht⟩
      exact ⟨t, by simp [ht]⟩
    · exact ⟨a :: xs, rfl⟩

private theorem mem_takeWhile_pred {α : Type*} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, hx => by simp [List.takeWhile] at hx
  | a :: xs, x, hx => by
    dsimp [List.takeWhile] at hx
    split at hx
    · next hpa =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact mem_takeWhile_pred hx
    · simp at hx

private theorem takeWhile_append_of_all {α : Type*} (p : α → Bool) :
    ∀ {as bs : List α}, (∀ x ∈ as, p x = true) →
      (as ++ bs).takeWhile p = as ++ bs.takeWhile p
  | [], _, _ => rfl
  | a :: as, bs, hall => by
    have ha : p a = true := hall a (by simp)
    have htail : ∀ x ∈ as, p x = true := fun x hx => hall x (by simp [hx])
    simp [ha, takeWhile_append_of_all p htail]

private theorem takeWhile_eq_nil_of_false {α : Type*} (p : α → Bool) :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = false) → xs.takeWhile p = []
  | [], _ => rfl
  | a :: xs, hall => by
    have ha : p a = false := hall a (by simp)
    simp [List.takeWhile, ha]

private theorem take_add_eq {α : Type*} :
    ∀ (xs : List α) (c m : Nat), c ≤ xs.length →
      xs.take (c + m) = xs.take c ++ (xs.drop c).take m
  | xs, 0, m, _ => by simp
  | [], _ + 1, _, hc => by simp at hc
  | x :: xs, c + 1, m, hc => by
    have hc' : c ≤ xs.length := Nat.le_of_succ_le_succ hc
    rw [Nat.succ_add]
    exact congrArg (x :: ·) (take_add_eq xs c m hc')

private theorem take_add_takeWhile_drop {α : Type*} (xs : List α) (c : Nat) (p : α → Bool)
    (hc : c ≤ xs.length) :
    xs.take (c + ((xs.drop c).takeWhile p).length) = xs.take c ++ (xs.drop c).takeWhile p := by
  rw [take_add_eq xs c _ hc, take_length_of_prefix (takeWhile_prefix p (xs.drop c))]

private theorem take_add_takeWhile_drop_eq_takeWhile {α : Type*} (xs : List α) (c : Nat)
    (p : α → Bool) (hc : c ≤ xs.length) (hall : ∀ x ∈ xs.take c, p x = true) :
    xs.take (c + ((xs.drop c).takeWhile p).length) = xs.takeWhile p := by
  rw [take_add_takeWhile_drop xs c p hc, ← takeWhile_append_of_all p hall,
    List.take_append_drop]

private theorem add_takeWhile_drop_length_le {α : Type*} (xs : List α) (c : Nat) (p : α → Bool)
    (hc : c ≤ xs.length) :
    c + ((xs.drop c).takeWhile p).length ≤ xs.length := by
  have h1 : ((xs.drop c).takeWhile p).length ≤ (xs.drop c).length :=
    prefix_length_le (takeWhile_prefix p (xs.drop c))
  have h2 : (xs.drop c).length = xs.length - c := by simp
  omega

private theorem projWire_append {n : Nat} {M : Type} (q : Fin n) (xs ys : List (Fin n × M)) :
    projWire q (xs ++ ys) = projWire q xs ++ projWire q ys := by
  exact List.filterMap_append

private theorem projWire_map_pair {n : Nat} {M : Type} (q r : Fin n) (ms : List M) :
    projWire q (ms.map fun m => (r, m)) = if r = q then ms else [] := by
  induction ms with
  | nil => simp [projWire]
  | cons m ms ih =>
    by_cases h : r = q <;> simp [projWire, h]

private def gatherPrefix {n : Nat} {M : Type} (f : Fin n → List M) :
    (k : Nat) → k ≤ n → List (Fin n × M)
  | 0, _ => []
  | k + 1, hk =>
    gatherPrefix f k (Nat.le_of_succ_le hk) ++
      (f ⟨k, hk⟩).map (fun m => (⟨k, hk⟩, m))

/-- Combine per-sender payload lists into a single ordered inbox across `0, ..., n - 1`. -/
def gatherWire {n : Nat} {M : Type} (f : Fin n → List M) : List (Fin n × M) :=
  gatherPrefix f n (Nat.le_refl n)

private theorem projWire_gatherPrefix {n : Nat} {M : Type} (f : Fin n → List M) (q : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      projWire q (gatherPrefix f k hk) = if q.val < k then f q else []
  | 0, _ => by simp [gatherPrefix, projWire]
  | k + 1, hk => by
    rw [gatherPrefix, projWire_append, projWire_gatherPrefix f q k (Nat.le_of_succ_le hk),
      projWire_map_pair]
    by_cases hqk : q.val < k
    · have hne : (⟨k, hk⟩ : Fin n) ≠ q := fun h => by
        have heq : k = q.val := congrArg Fin.val h
        omega
      have hlt : q.val < k + 1 := by omega
      simp [hqk, hne, hlt]
    · by_cases heq : q.val = k
      · have hq : (⟨k, hk⟩ : Fin n) = q := Fin.ext heq.symm
        have hlt : q.val < k + 1 := by omega
        simp [hqk, hq, hlt]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ q := fun h => heq (congrArg Fin.val h).symm
        have hnot : ¬ q.val < k + 1 := by omega
        simp [hqk, hne, hnot]

private theorem projWire_gatherWire {n : Nat} {M : Type} (f : Fin n → List M) (q : Fin n) :
    projWire q (gatherWire f) = f q := by
  rw [gatherWire, projWire_gatherPrefix, ite_eq_left q.isLt]

private theorem mem_filterFor_tag {n : Nat} {M : Type} {p : Fin n} {stepIdx : Nat}
    {sends : List (Fin n × M)} {tm : TaggedMsg M}
    (h : tm ∈ filterFor p stepIdx sends) : tm.1 = stepIdx := by
  obtain ⟨m, _, hm⟩ := List.mem_filterMap.mp h
  split at hm
  · cases hm
    rfl
  · contradiction

/-! ## 3. Occurrence-level delivery schedule certified by `SyncExecution` -/

private theorem sentOnWirePrefix_mono {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (stopAfter : Fin n → Option Nat)
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) {a b : Nat} (hab : a ≤ b) :
    sentOnWirePrefix P inputs stopAfter arrivals q p a <+:
      sentOnWirePrefix P inputs stopAfter arrivals q p b := by
  induction hab with
  | refl => exact prefix_refl _
  | @step _ _ ih => exact prefix_trans ih (prefix_append_right _ _)

private theorem sentOnWirePrefix_tag_lt {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (stopAfter : Fin n → Option Nat)
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) :
    ∀ (t : Nat) {tm : TaggedMsg M},
      tm ∈ sentOnWirePrefix P inputs stopAfter arrivals q p t → tm.1 < t
  | 0, _, h => by simp [sentOnWirePrefix] at h
  | t + 1, tm, h => by
    simp only [sentOnWirePrefix, List.mem_append] at h
    rcases h with h | h
    · exact Nat.lt_succ_of_lt (sentOnWirePrefix_tag_lt P inputs stopAfter arrivals q p t h)
    · have htag := mem_filterFor_tag h
      omega

private theorem sentOnWirePrefix_eq_of_stopped {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (stopAfter : Fin n → Option Nat)
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) {L t : Nat}
    (hstop : stopAfter q = some L) (hle : L ≤ t) :
    sentOnWirePrefix P inputs stopAfter arrivals q p t =
      sentOnWirePrefix P inputs stopAfter arrivals q p L := by
  induction hle with
  | refl => rfl
  | @step t hlt ih =>
    have hnot : ¬ t < L := Nat.not_lt.mpr hlt
    simp [sentOnWirePrefix, sentOnWireAt, syncStepSends, hstop, hnot, filterFor, ih]

private theorem deliveredOnWirePrefix_len_mono {n : Nat} {M : Type}
    (arrivals : Fin n → Nat → List (Fin n × M)) (q p : Fin n) {a b : Nat} (hab : a ≤ b) :
    (deliveredOnWirePrefix arrivals q p a).length ≤
      (deliveredOnWirePrefix arrivals q p b).length := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step _ _ ih =>
    simp only [deliveredOnWirePrefix, List.length_append]
    omega

private theorem exists_crossing_tick {f : Nat → Nat} (hf0 : f 0 = 0)
    {i u : Nat} (hu : i < f u) :
    ∃ d, f d ≤ i ∧ i < f (d + 1) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : i < f u
    · exact ih h
    · exact ⟨u, Nat.le_of_not_gt h, hu⟩

/-- Every sent occurrence on directed wire `q → p` in any `SyncExecution` has a
unique delivery tick `deliverStep` strictly after its sender step
(`sendStep < deliverStep`, i.e., real time `sendStep + 1 < deliverStep + 1`),
and preserves its payload verbatim. -/
theorem SyncExecution.occurrence_schedule {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (t : Nat) {i : Nat} {sendStep : Nat} {payload : M}
    (hi : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t)[i]? =
      some (sendStep, payload)) :
    ∃ deliverStep : Nat,
      (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i ∧
      i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length ∧
      (∀ d, (deliveredOnWirePrefix E.arrivals q p d).length ≤ i →
        i < (deliveredOnWirePrefix E.arrivals q p (d + 1)).length → d = deliverStep) ∧
      sendStep < deliverStep ∧
      (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]? = some payload := by
  have hlen_t : i < (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t).length :=
    (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨u, hu⟩ := E.eventualDelivery q p t
  obtain ⟨d, hd_le, hd_lt⟩ :=
    exists_crossing_tick (f := fun k => (deliveredOnWirePrefix E.arrivals q p k).length)
      rfl (Nat.lt_of_lt_of_le hlen_t hu)
  have hcf := E.causalFIFO q p d
  have hlen_d : i < (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d).length := by
    have h1 := prefix_length_le hcf
    simp only [List.length_map] at h1
    omega
  have heq_td : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d)[i]? =
      some (sendStep, payload) := by
    rcases Nat.le_total d t with hdt | htd
    · rw [← prefix_getElem?_eq (sentOnWirePrefix_mono P E.inputs E.stopAfter E.arrivals q p hdt) hlen_d]
      exact hi
    · rw [prefix_getElem?_eq (sentOnWirePrefix_mono P E.inputs E.stopAfter E.arrivals q p htd) hlen_t]
      exact hi
  refine ⟨d, hd_le, hd_lt, ?_, ?_, ?_⟩
  · intro d' hd'_le hd'_lt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d' + 1 ≤ d by omega)
      omega
    · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d + 1 ≤ d' by omega)
      omega
  · have hmem : (sendStep, payload) ∈ sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d := by
      have hget : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d)[i] =
          (sendStep, payload) := by
        have hsome := List.getElem?_eq_getElem hlen_d
        rw [heq_td] at hsome
        simpa using hsome.symm
      rw [← hget]
      exact List.getElem_mem hlen_d
    exact sentOnWirePrefix_tag_lt P E.inputs E.stopAfter E.arrivals q p d hmem
  · have hmap_get : ((sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d).map Prod.snd)[i]? =
        some payload := by
      simp [heq_td]
    exact (prefix_getElem?_eq hcf hd_lt).symm.trans hmap_get

/-- Delivery ticks on any directed wire `q → p` are FIFO-monotone in occurrence index. -/
theorem SyncExecution.fifo_order {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) {i₁ i₂ d₁ d₂ : Nat} (hlt : i₁ < i₂)
    (h₁ : (deliveredOnWirePrefix E.arrivals q p d₁).length ≤ i₁)
    (h₂ : i₂ < (deliveredOnWirePrefix E.arrivals q p (d₂ + 1)).length) :
    d₁ ≤ d₂ := by
  by_contra hgt
  have hle : d₂ + 1 ≤ d₁ := by omega
  have hm := deliveredOnWirePrefix_len_mono E.arrivals q p hle
  omega

/-! ## 4. Welch logical-clock + cumulative-log FIFO simulator on `CrashFLP` -/

/-- Physical carrier packet: the sender's cumulative step-tagged outgoing log for
one destination. -/
abbrev Carrier (M : Type) := List (TaggedMsg M)

/-- Local state of the asynchronous Welch + cumulative-log FIFO simulator. -/
structure SimState (n : Nat) (M S : Type) where
  clock : Nat
  protoState : S
  outLog : Fin n → Carrier M
  known : Fin n → Carrier M
  cursor : Fin n → Nat
  inboxes : List (List (Fin n × M))

private def broadcastPrefix {n : Nat} {M : Type} (outLog : Fin n → Carrier M) :
    (k : Nat) → k ≤ n → List (Fin n × Carrier M)
  | 0, _ => []
  | k + 1, hk =>
    broadcastPrefix outLog k (Nat.le_of_succ_le hk) ++ [(⟨k, hk⟩, outLog ⟨k, hk⟩)]

/-- Emit the updated cumulative outgoing log to every destination `0, ..., n - 1`. -/
def broadcastSends {n : Nat} {M : Type} (outLog : Fin n → Carrier M) :
    List (Fin n × Carrier M) :=
  broadcastPrefix outLog n (Nat.le_refl n)

private theorem broadcastPrefix_length {n : Nat} {M : Type}
    (outLog : Fin n → Carrier M) :
    ∀ (k : Nat) (hk : k ≤ n), (broadcastPrefix outLog k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [broadcastPrefix, broadcastPrefix_length outLog k (Nat.le_of_succ_le hk)]

private theorem broadcastPrefix_getElem? {n : Nat} {M : Type}
    (outLog : Fin n → Carrier M) :
    ∀ (k : Nat) (hk : k ≤ n) (p : Fin n), p.val < k →
      (broadcastPrefix outLog k hk)[p.val]? = some (p, outLog p)
  | 0, _, _, hp => by omega
  | k + 1, hk, p, hp => by
    rw [broadcastPrefix]
    by_cases hlt : p.val < k
    · have hlen : p.val < (broadcastPrefix outLog k (Nat.le_of_succ_le hk)).length := by
        rw [broadcastPrefix_length]; exact hlt
      rw [List.getElem?_append_left hlen]
      exact broadcastPrefix_getElem? outLog k (Nat.le_of_succ_le hk) p hlt
    · have heq : p.val = k := by omega
      have hfin : (⟨k, hk⟩ : Fin n) = p := Fin.ext heq.symm
      have hidx : p.val = (broadcastPrefix outLog k (Nat.le_of_succ_le hk)).length + 0 := by
        rw [broadcastPrefix_length]; omega
      rw [hidx, getElem?_append_right_eq]
      simp [hfin]

private theorem broadcastPrefix_spec {n : Nat} {M : Type}
    (outLog : Fin n → Carrier M) :
    ∀ (k : Nat) (hk : k ≤ n) {i : Nat} {p : Fin n} {snap : Carrier M},
      (broadcastPrefix outLog k hk)[i]? = some (p, snap) → snap = outLog p
  | 0, _, _, _, _, h => by simp [broadcastPrefix] at h
  | k + 1, hk, i, p, snap, h => by
    rw [broadcastPrefix] at h
    rcases getElem?_append_cases h with h1 | h2
    · exact broadcastPrefix_spec outLog k (Nat.le_of_succ_le hk) h1
    · cases hj : i - (broadcastPrefix outLog k (Nat.le_of_succ_le hk)).length with
      | zero =>
        rw [hj] at h2
        simp at h2
        rcases h2 with ⟨hp, hsnap⟩
        rw [← hp, ← hsnap]
      | succ _ =>
        rw [hj] at h2
        simp at h2

private theorem broadcastSends_getElem? {n : Nat} {M : Type}
    (outLog : Fin n → Carrier M) (p : Fin n) :
    (broadcastSends outLog)[p.val]? = some (p, outLog p) :=
  broadcastPrefix_getElem? outLog n (Nat.le_refl n) p p.isLt

private theorem broadcastSends_spec {n : Nat} {M : Type}
    (outLog : Fin n → Carrier M) {i : Nat} {p : Fin n} {snap : Carrier M}
    (h : (broadcastSends outLog)[i]? = some (p, snap)) : snap = outLog p :=
  broadcastPrefix_spec outLog n (Nat.le_refl n) h

/-- Incorporate an incoming physical carrier packet by retaining the longer
cumulative snapshot from its sender (a higher snapshot subsumes any late lower
snapshot). -/
def updateKnown {n : Nat} {M : Type} (known : Fin n → Carrier M)
    (recv : Option (Fin n × Carrier M)) : Fin n → Carrier M :=
  match recv with
  | none => known
  | some (src, snap) =>
    Function.update known src (if (known src).length < snap.length then snap else known src)

private theorem length_le_updateKnown_self {n : Nat} {M : Type}
    (known : Fin n → Carrier M) (src : Fin n) (snap : Carrier M) :
    snap.length ≤ (updateKnown known (some (src, snap)) src).length := by
  have h : updateKnown known (some (src, snap)) src =
      if (known src).length < snap.length then snap else known src := by
    simp [updateKnown]
  rw [h]
  split
  · exact Nat.le_refl _
  · omega

/-- One physical asynchronous step of the Welch + cumulative-log FIFO simulator:
update the sender snapshot table, release the unseen eligible prefix (tag
strictly below the current logical clock) per sender, run one synchronous step
of `P`, append outgoing tagged messages, and transmit cumulative carrier logs. -/
def simTransition {n : Nat} {M S : Type} (P : SyncProtocol n M S) (p : Fin n)
    (st : SimState n M S) (recv : Option (Fin n × Carrier M)) :
    CrashFLP.Result n (Carrier M) (SimState n M S) :=
  let known' := updateKnown st.known recv
  let elig : Fin n → List (TaggedMsg M) := fun q =>
    ((known' q).drop (st.cursor q)).takeWhile (fun tm => decide (tm.1 < st.clock))
  let inbox := gatherWire fun q => (elig q).map Prod.snd
  let res := P.transition p st.clock st.protoState inbox
  let newOutLog : Fin n → Carrier M := fun r =>
    st.outLog r ++ filterFor r st.clock res.sends
  let newCursor : Fin n → Nat := fun q =>
    st.cursor q + (elig q).length
  { localState :=
      { clock := st.clock + 1
        protoState := res.localState
        outLog := newOutLog
        known := known'
        cursor := newCursor
        inboxes := st.inboxes ++ [inbox] }
    sends := broadcastSends newOutLog
    decision := res.decision }

/-- The asynchronous `CrashFLP.Protocol` simulating `P` over unordered reliable
channels. -/
def simProtocol {n : Nat} {M S : Type} (P : SyncProtocol n M S) :
    CrashFLP.Protocol n (Carrier M) (SimState n M S) where
  init p b :=
    { clock := 0
      protoState := P.init p b
      outLog := fun _ => []
      known := fun _ => []
      cursor := fun _ => 0
      inboxes := [] }
  transition := simTransition P

/-! ## 5. Local tape replay and consolidated simulator invariant (`SimInv`) -/

private def tapeState {n : Nat} {M S : Type} (P : SyncProtocol n M S) (p : Fin n) (s₀ : S)
    (inboxes : List (List (Fin n × M))) : Nat → S
  | 0 => s₀
  | k + 1 => (P.transition p k (tapeState P p s₀ inboxes k) (inboxes[k]?.getD [])).localState

private def tapeSendsAt {n : Nat} {M S : Type} (P : SyncProtocol n M S) (p : Fin n) (s₀ : S)
    (inboxes : List (List (Fin n × M))) (k : Nat) : List (Fin n × M) :=
  (P.transition p k (tapeState P p s₀ inboxes k) (inboxes[k]?.getD [])).sends

private def tapeDecisionAt {n : Nat} {M S : Type} (P : SyncProtocol n M S) (p : Fin n) (s₀ : S)
    (inboxes : List (List (Fin n × M))) (k : Nat) : Option Bool :=
  (P.transition p k (tapeState P p s₀ inboxes k) (inboxes[k]?.getD [])).decision

private def tapeOutLog {n : Nat} {M S : Type} (P : SyncProtocol n M S) (q p : Fin n) (s₀ : S)
    (inboxes : List (List (Fin n × M))) : Nat → Carrier M
  | 0 => []
  | k + 1 => tapeOutLog P q p s₀ inboxes k ++ filterFor p k (tapeSendsAt P q s₀ inboxes k)

private def tapeDelivered {n : Nat} {M : Type} (q : Fin n)
    (inboxes : List (List (Fin n × M))) : Nat → List M
  | 0 => []
  | k + 1 => tapeDelivered q inboxes k ++ projWire q (inboxes[k]?.getD [])

private theorem tapeState_of_prefix {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (p : Fin n) (s₀ : S) {inboxes₁ inboxes₂ : List (List (Fin n × M))}
    (hpre : inboxes₁ <+: inboxes₂) :
    ∀ {k : Nat}, k ≤ inboxes₁.length →
      tapeState P p s₀ inboxes₂ k = tapeState P p s₀ inboxes₁ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < inboxes₁.length := Nat.lt_of_succ_le hk
    simp only [tapeState, tapeState_of_prefix P p s₀ hpre (Nat.le_of_lt hk'),
      prefix_getElem?_eq hpre hk']

private theorem tapeSendsAt_of_prefix {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (p : Fin n) (s₀ : S) {inboxes₁ inboxes₂ : List (List (Fin n × M))}
    (hpre : inboxes₁ <+: inboxes₂) {k : Nat} (hk : k < inboxes₁.length) :
    tapeSendsAt P p s₀ inboxes₂ k = tapeSendsAt P p s₀ inboxes₁ k := by
  simp only [tapeSendsAt, tapeState_of_prefix P p s₀ hpre (Nat.le_of_lt hk),
    prefix_getElem?_eq hpre hk]

private theorem tapeDecisionAt_of_prefix {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (p : Fin n) (s₀ : S) {inboxes₁ inboxes₂ : List (List (Fin n × M))}
    (hpre : inboxes₁ <+: inboxes₂) {k : Nat} (hk : k < inboxes₁.length) :
    tapeDecisionAt P p s₀ inboxes₂ k = tapeDecisionAt P p s₀ inboxes₁ k := by
  simp only [tapeDecisionAt, tapeState_of_prefix P p s₀ hpre (Nat.le_of_lt hk),
    prefix_getElem?_eq hpre hk]

private theorem tapeOutLog_of_prefix {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (q p : Fin n) (s₀ : S) {inboxes₁ inboxes₂ : List (List (Fin n × M))}
    (hpre : inboxes₁ <+: inboxes₂) :
    ∀ {k : Nat}, k ≤ inboxes₁.length →
      tapeOutLog P q p s₀ inboxes₂ k = tapeOutLog P q p s₀ inboxes₁ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < inboxes₁.length := Nat.lt_of_succ_le hk
    simp only [tapeOutLog, tapeOutLog_of_prefix P q p s₀ hpre (Nat.le_of_lt hk'),
      tapeSendsAt_of_prefix P q s₀ hpre hk']

private theorem tapeDelivered_of_prefix {n : Nat} {M : Type} (q : Fin n)
    {inboxes₁ inboxes₂ : List (List (Fin n × M))}
    (hpre : inboxes₁ <+: inboxes₂) :
    ∀ {k : Nat}, k ≤ inboxes₁.length →
      tapeDelivered q inboxes₂ k = tapeDelivered q inboxes₁ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < inboxes₁.length := Nat.lt_of_succ_le hk
    simp only [tapeDelivered, tapeDelivered_of_prefix q hpre (Nat.le_of_lt hk'),
      prefix_getElem?_eq hpre hk']

private theorem tapeOutLog_tag_lt {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (q p : Fin n) (s₀ : S) (inboxes : List (List (Fin n × M))) :
    ∀ (k : Nat) {tm : TaggedMsg M}, tm ∈ tapeOutLog P q p s₀ inboxes k → tm.1 < k
  | 0, _, h => by simp [tapeOutLog] at h
  | k + 1, tm, h => by
    simp only [tapeOutLog, List.mem_append] at h
    rcases h with h | h
    · exact Nat.lt_succ_of_lt (tapeOutLog_tag_lt P q p s₀ inboxes k h)
    · have htag := mem_filterFor_tag h
      omega

private theorem tapeOutLog_split {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (q p : Fin n) (s₀ : S) (inboxes : List (List (Fin n × M)))
    {a b : Nat} (hab : a ≤ b) :
    ∃ suf, tapeOutLog P q p s₀ inboxes b = tapeOutLog P q p s₀ inboxes a ++ suf ∧
      ∀ tm ∈ suf, a ≤ tm.1 := by
  induction hab with
  | refl => exact ⟨[], by simp, by simp⟩
  | @step b hab ih =>
    rcases ih with ⟨suf, heq, hall⟩
    refine ⟨suf ++ filterFor p b (tapeSendsAt P q s₀ inboxes b), ?_, ?_⟩
    · rw [tapeOutLog, heq, List.append_assoc]
    · intro tm htm
      rw [List.mem_append] at htm
      rcases htm with htm | htm
      · exact hall tm htm
      · exact (mem_filterFor_tag htm).symm ▸ hab

private theorem takeWhile_lt_prefix_tapeOutLog {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (q p : Fin n) (s₀ : S) (inboxes : List (List (Fin n × M)))
    {L : Carrier M} {c k : Nat}
    (hL : L <+: tapeOutLog P q p s₀ inboxes c) :
    L.takeWhile (fun tm => decide (tm.1 < k)) <+:
      tapeOutLog P q p s₀ inboxes (min k c) := by
  by_cases hck : c ≤ k
  · have hmin : min k c = c := by omega
    rw [hmin]
    exact prefix_trans (takeWhile_prefix _ L) hL
  · have hkc : k ≤ c := Nat.le_of_not_ge hck
    have hmin : min k c = k := by omega
    rw [hmin]
    obtain ⟨suf, hsplit, hsuf⟩ := tapeOutLog_split P q p s₀ inboxes hkc
    by_cases hlen : L.length ≤ (tapeOutLog P q p s₀ inboxes k).length
    · have hLk : L <+: tapeOutLog P q p s₀ inboxes k :=
        prefix_of_prefix_of_length_le hL ⟨suf, hsplit.symm⟩ hlen
      exact prefix_trans (takeWhile_prefix _ L) hLk
    · have hge : (tapeOutLog P q p s₀ inboxes k).length ≤ L.length := Nat.le_of_not_ge hlen
      have hkL : tapeOutLog P q p s₀ inboxes k <+: L :=
        prefix_of_prefix_of_length_le ⟨suf, hsplit.symm⟩ hL hge
      rcases hkL with ⟨tail, htail⟩
      rcases hL with ⟨rest, hrest⟩
      have hcat : tapeOutLog P q p s₀ inboxes k ++ (tail ++ rest) =
          tapeOutLog P q p s₀ inboxes k ++ suf := by
        rw [← List.append_assoc, htail, hrest, hsplit]
      have hsuf_eq : tail ++ rest = suf := by simpa using hcat
      have hpre_all : ∀ tm ∈ tapeOutLog P q p s₀ inboxes k, decide (tm.1 < k) = true := by
        intro tm htm
        have hlt := tapeOutLog_tag_lt P q p s₀ inboxes k htm
        simp [hlt]
      have htail_none : ∀ tm ∈ tail, decide (tm.1 < k) = false := by
        intro tm htm
        have hmem : tm ∈ suf := by
          rw [← hsuf_eq]
          exact List.mem_append.mpr (Or.inl htm)
        have hge' := hsuf tm hmem
        have hnot : ¬ tm.1 < k := by omega
        simp [hnot]
      rw [← htail, takeWhile_append_of_all _ hpre_all,
        takeWhile_eq_nil_of_false _ htail_none, List.append_nil]

/-- Consolidated inductive invariant of reachable simulator configurations. -/
private structure SimInv {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (c : CrashFLP.Config n (Carrier M) (SimState n M S)) : Prop where
  len_eq : ∀ p, (c p).localState.inboxes.length = (c p).localState.clock
  state_eq : ∀ p,
    (c p).localState.protoState =
      tapeState P p (P.init p (inputs p)) (c p).localState.inboxes (c p).localState.clock
  outLog_eq : ∀ q p,
    (c q).localState.outLog p =
      tapeOutLog P q p (P.init q (inputs q)) (c q).localState.inboxes (c q).localState.clock
  sent_prefix : ∀ (q : Fin n) (i : Nat) (p : Fin n) (snap : Carrier M),
    (c q).sent[i]? = some (p, snap) → snap <+: (c q).localState.outLog p
  known_prefix : ∀ p q,
    (c p).localState.known q <+: (c q).localState.outLog p
  cursor_le : ∀ p q,
    (c p).localState.cursor q ≤ ((c p).localState.known q).length
  cursor_tags : ∀ p q tm,
    tm ∈ ((c p).localState.known q).take ((c p).localState.cursor q) →
      tm.1 < (c p).localState.clock
  delivered_eq : ∀ p q,
    tapeDelivered q (c p).localState.inboxes (c p).localState.clock =
      (((c p).localState.known q).take ((c p).localState.cursor q)).map Prod.snd
  causal_prefix : ∀ p q k,
    k < (c p).localState.clock →
      tapeDelivered q (c p).localState.inboxes (k + 1) <+:
        (tapeOutLog P q p (P.init q (inputs q)) (c q).localState.inboxes
          (min k (c q).localState.clock)).map Prod.snd
  decided_iff : ∀ p b,
    (c p).decided b ↔
      ∃ k < (c p).localState.clock,
        tapeDecisionAt P p (P.init p (inputs p)) (c p).localState.inboxes k = some b

private theorem received_eq_some_sent {n : Nat} {M S : Type}
    {c : CrashFLP.Config n M S} {e : CrashFLP.Event n} {src : Fin n} {payload : M}
    (he : e.Enabled c) (hr : CrashFLP.Protocol.received c e = some (src, payload)) :
    ∃ idx : Nat, (c src).sent[idx]? = some (e.actor, payload) := by
  rcases e with ⟨p, _ | m⟩
  · simp [CrashFLP.Protocol.received] at hr
  · obtain ⟨pay, hp, _⟩ := he
    simp [CrashFLP.Protocol.received, hp] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨m.index, hp⟩

private theorem updateKnown_prefix {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    {inputs : Fin n → Bool} {c : CrashFLP.Config n (Carrier M) (SimState n M S)}
    {e : CrashFLP.Event n} (hinv : SimInv P inputs c) (he : e.Enabled c) (q : Fin n) :
    (c e.actor).localState.known q <+:
      updateKnown (c e.actor).localState.known (CrashFLP.Protocol.received c e) q := by
  cases hrecv : CrashFLP.Protocol.received c e with
  | none => exact prefix_refl _
  | some pair =>
    rcases pair with ⟨src, snap⟩
    by_cases hq : q = src
    · subst q
      have hupd : updateKnown (c e.actor).localState.known (some (src, snap)) src =
          if ((c e.actor).localState.known src).length < snap.length then
            snap
          else
            (c e.actor).localState.known src := by
        simp [updateKnown]
      rw [hupd]
      split
      · next hlt =>
        obtain ⟨idx, hidx⟩ := received_eq_some_sent he hrecv
        exact prefix_of_prefix_of_length_le
          (hinv.known_prefix e.actor src)
          (hinv.sent_prefix src idx e.actor snap hidx)
          (Nat.le_of_lt hlt)
      · exact prefix_refl _
    · simp [updateKnown, hq]

private theorem updateKnown_outLog_prefix {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    {inputs : Fin n → Bool} {c : CrashFLP.Config n (Carrier M) (SimState n M S)}
    {e : CrashFLP.Event n} (hinv : SimInv P inputs c) (he : e.Enabled c) (q : Fin n) :
    updateKnown (c e.actor).localState.known (CrashFLP.Protocol.received c e) q <+:
      (c q).localState.outLog e.actor := by
  cases hrecv : CrashFLP.Protocol.received c e with
  | none => exact hinv.known_prefix e.actor q
  | some pair =>
    rcases pair with ⟨src, snap⟩
    by_cases hq : q = src
    · subst q
      have hupd : updateKnown (c e.actor).localState.known (some (src, snap)) src =
          if ((c e.actor).localState.known src).length < snap.length then
            snap
          else
            (c e.actor).localState.known src := by
        simp [updateKnown]
      rw [hupd]
      split
      · obtain ⟨idx, hidx⟩ := received_eq_some_sent he hrecv
        exact hinv.sent_prefix src idx e.actor snap hidx
      · exact hinv.known_prefix e.actor src
    · simp [updateKnown, hq]
      exact hinv.known_prefix e.actor q

private theorem step_take_cursor_eq_takeWhile {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) {inputs : Fin n → Bool}
    {c : CrashFLP.Config n (Carrier M) (SimState n M S)} {e : CrashFLP.Event n}
    {p : Fin n} (hinv : SimInv P inputs c) (he : e.Enabled c) (hact : e.actor = p) (q : Fin n) :
    (((simProtocol P).step c e p).localState.known q).take
        (((simProtocol P).step c e p).localState.cursor q) =
      (((simProtocol P).step c e p).localState.known q).takeWhile
        (fun tm => decide (tm.1 < (c p).localState.clock)) := by
  subst hact
  rw [CrashFLP.Protocol.step_actor]
  dsimp only [simProtocol, simTransition]
  have hmono := updateKnown_prefix hinv he q
  have hcle := hinv.cursor_le e.actor q
  have hcle' : (c e.actor).localState.cursor q ≤
      (updateKnown (c e.actor).localState.known (CrashFLP.Protocol.received c e) q).length :=
    Nat.le_trans hcle (prefix_length_le hmono)
  have htake : (updateKnown (c e.actor).localState.known (CrashFLP.Protocol.received c e) q).take
      ((c e.actor).localState.cursor q) =
      ((c e.actor).localState.known q).take ((c e.actor).localState.cursor q) :=
    prefix_take_of_le hmono hcle
  apply take_add_takeWhile_drop_eq_takeWhile _ _ _ hcle'
  intro tm htm
  rw [htake] at htm
  have hlt := hinv.cursor_tags e.actor q tm htm
  simp [hlt]

private theorem step_emits_outLog {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (c : CrashFLP.Config n (Carrier M) (SimState n M S)) (e : CrashFLP.Event n)
    {q : Fin n} (hact : e.actor = q) (p : Fin n) :
    ∃ idx : Nat, ((simProtocol P).step c e q).sent[idx]? =
      some (p, ((simProtocol P).step c e q).localState.outLog p) := by
  subst hact
  rw [CrashFLP.Protocol.step_actor]
  dsimp only [simProtocol, simTransition]
  refine ⟨(c e.actor).sent.length + p.val, ?_⟩
  rw [getElem?_append_right_eq]
  exact broadcastSends_getElem? _ p

private theorem simInv_initial {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) :
    SimInv P inputs ((simProtocol P).initial inputs) := by
  refine
    { len_eq := fun _ => rfl
      state_eq := fun _ => rfl
      outLog_eq := fun _ _ => rfl
      sent_prefix := fun _ _ _ _ h => by simp [CrashFLP.Protocol.initial] at h
      known_prefix := fun _ _ => prefix_refl []
      cursor_le := fun _ _ => Nat.le_refl 0
      cursor_tags := fun _ _ _ h => by simp [CrashFLP.Protocol.initial, simProtocol] at h
      delivered_eq := fun _ _ => rfl
      causal_prefix := fun _ _ _ hk => by
        simp [CrashFLP.Protocol.initial, simProtocol] at hk
      decided_iff := fun _ _ => by
        simp [CrashFLP.Protocol.initial, simProtocol] }

private theorem simInv_step {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool)
    {c : CrashFLP.Config n (Carrier M) (SimState n M S)} {e : CrashFLP.Event n}
    (hinv : SimInv P inputs c) (he : e.Enabled c) :
    SimInv P inputs ((simProtocol P).step c e) := by
  let a := e.actor
  let st := (c a).localState
  let recv := CrashFLP.Protocol.received c e
  let known' := updateKnown st.known recv
  let elig : Fin n → List (TaggedMsg M) := fun q =>
    ((known' q).drop (st.cursor q)).takeWhile (fun tm => decide (tm.1 < st.clock))
  let inbox := gatherWire fun q => (elig q).map Prod.snd
  let res := P.transition a st.clock st.protoState inbox
  let newOutLog : Fin n → Carrier M := fun r =>
    st.outLog r ++ filterFor r st.clock res.sends
  let newCursor : Fin n → Nat := fun q =>
    st.cursor q + (elig q).length
  let newInboxes := st.inboxes ++ [inbox]
  have hknown_mono : ∀ q, st.known q <+: known' q := updateKnown_prefix hinv he
  have hknown_pre : ∀ q, known' q <+: (c q).localState.outLog a :=
    updateKnown_outLog_prefix hinv he
  have hlen : st.inboxes.length = st.clock := hinv.len_eq a
  have hpre_inboxes : st.inboxes <+: newInboxes := prefix_append_right _ _
  have hnew_at : newInboxes[st.clock]? = some inbox := by
    have hidx : st.clock = st.inboxes.length + 0 := by omega
    change (st.inboxes ++ [inbox])[st.clock]? = some inbox
    rw [hidx, getElem?_append_right_eq]
    rfl
  have hstate_at : tapeState P a (P.init a (inputs a)) newInboxes st.clock = st.protoState := by
    rw [tapeState_of_prefix P a (P.init a (inputs a)) hpre_inboxes
      (by rw [hinv.len_eq a]), ← hinv.state_eq a]
  have hstep_outLog_mono : ∀ q p,
      (c q).localState.outLog p <+: ((simProtocol P).step c e q).localState.outLog p := by
    intro q p
    by_cases hq : q = a
    · subst q
      rw [CrashFLP.Protocol.step_actor]
      exact prefix_append_right _ _
    · rw [CrashFLP.Protocol.step_other _ _ _ hq]
  have houtLog_min_mono : ∀ q p k,
      (tapeOutLog P q p (P.init q (inputs q)) (c q).localState.inboxes
        (min k (c q).localState.clock)).map Prod.snd <+:
      (tapeOutLog P q p (P.init q (inputs q)) ((simProtocol P).step c e q).localState.inboxes
        (min k ((simProtocol P).step c e q).localState.clock)).map Prod.snd := by
    intro q p k
    by_cases hq : q = a
    · subst q
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      have hle1 : min k st.clock ≤ st.inboxes.length := by omega
      have hle2 : min k st.clock ≤ min k (st.clock + 1) := by omega
      rw [← tapeOutLog_of_prefix P a p (P.init a (inputs a)) hpre_inboxes hle1]
      obtain ⟨suf, hsuf, _⟩ := tapeOutLog_split P a p (P.init a (inputs a)) newInboxes hle2
      exact prefix_map Prod.snd ⟨suf, hsuf.symm⟩
    · rw [CrashFLP.Protocol.step_other _ _ _ hq]
  have htake_eq : ∀ q,
      (known' q).take (newCursor q) = (known' q).takeWhile (fun tm => decide (tm.1 < st.clock)) := by
    intro q
    simpa [CrashFLP.Protocol.step_actor, simProtocol, simTransition] using
      step_take_cursor_eq_takeWhile P hinv he rfl q
  have hdeliv_a : ∀ q,
      tapeDelivered q newInboxes (st.clock + 1) =
        ((known' q).take (newCursor q)).map Prod.snd := by
    intro q
    have hcle := hinv.cursor_le a q
    have hcle' : st.cursor q ≤ (known' q).length :=
      Nat.le_trans hcle (prefix_length_le (hknown_mono q))
    have htake_old : (known' q).take (st.cursor q) = (st.known q).take (st.cursor q) :=
      prefix_take_of_le (hknown_mono q) hcle
    have hsplit_take : (known' q).take (newCursor q) =
        (st.known q).take (st.cursor q) ++ elig q := by
      rw [← htake_old]
      exact take_add_takeWhile_drop (known' q) (st.cursor q) _ hcle'
    rw [tapeDelivered, hnew_at, Option.getD_some]
    rw [tapeDelivered_of_prefix q hpre_inboxes (by omega : st.clock ≤ st.inboxes.length)]
    rw [hinv.delivered_eq a q, projWire_gatherWire, ← List.map_append, ← hsplit_take]
  refine
    { len_eq := ?_
      state_eq := ?_
      outLog_eq := ?_
      sent_prefix := ?_
      known_prefix := ?_
      cursor_le := ?_
      cursor_tags := ?_
      delivered_eq := ?_
      causal_prefix := ?_
      decided_iff := ?_ }
  · intro p
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      change (st.inboxes ++ [inbox]).length = st.clock + 1
      simp [hlen]
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact hinv.len_eq p
  · intro p
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      change res.localState = tapeState P a (P.init a (inputs a)) newInboxes (st.clock + 1)
      rw [tapeState, hstate_at, hnew_at]
      rfl
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact hinv.state_eq p
  · intro q p
    by_cases hq : q = a
    · subst q
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      change newOutLog p = tapeOutLog P a p (P.init a (inputs a)) newInboxes (st.clock + 1)
      rw [tapeOutLog, tapeOutLog_of_prefix P a p (P.init a (inputs a)) hpre_inboxes
        (by omega : st.clock ≤ st.inboxes.length), ← hinv.outLog_eq a p,
        tapeSendsAt, hstate_at, hnew_at]
      rfl
    · rw [CrashFLP.Protocol.step_other _ _ _ hq]
      exact hinv.outLog_eq q p
  · intro q i p snap hsent
    by_cases hq : q = a
    · subst q
      rw [CrashFLP.Protocol.step_actor] at hsent ⊢
      dsimp only [simProtocol, simTransition] at hsent ⊢
      rcases getElem?_append_cases hsent with hold | hnew
      · exact prefix_trans (hinv.sent_prefix a i p snap hold) (prefix_append_right _ _)
      · rw [broadcastSends_spec _ hnew]
    · rw [CrashFLP.Protocol.step_other _ _ _ hq] at hsent ⊢
      exact hinv.sent_prefix q i p snap hsent
  · intro p q
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      exact prefix_trans (hknown_pre q) (hstep_outLog_mono q a)
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact prefix_trans (hinv.known_prefix p q) (hstep_outLog_mono q p)
  · intro p q
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      exact add_takeWhile_drop_length_le (known' q) (st.cursor q) _
        (Nat.le_trans (hinv.cursor_le a q) (prefix_length_le (hknown_mono q)))
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact hinv.cursor_le p q
  · intro p q tm htm
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor] at htm ⊢
      dsimp only [simProtocol, simTransition] at htm ⊢
      change tm ∈ (known' q).take (newCursor q) at htm
      rw [htake_eq q] at htm
      have hpred := mem_takeWhile_pred htm
      have hlt : tm.1 < st.clock := by simpa using hpred
      exact Nat.lt_succ_of_lt hlt
    · rw [CrashFLP.Protocol.step_other _ _ _ hp] at htm ⊢
      exact hinv.cursor_tags p q tm htm
  · intro p q
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      exact hdeliv_a q
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact hinv.delivered_eq p q
  · intro p q k hk
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor] at hk ⊢
      dsimp only [simProtocol, simTransition] at hk ⊢
      change k < st.clock + 1 at hk
      change tapeDelivered q newInboxes (k + 1) <+: _
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [tapeDelivered_of_prefix q hpre_inboxes (by omega : k + 1 ≤ st.inboxes.length)]
        exact prefix_trans (hinv.causal_prefix a q k hlt) (houtLog_min_mono q a k)
      · rw [hdeliv_a q, htake_eq q]
        have hkp : known' q <+:
            tapeOutLog P q a (P.init q (inputs q)) (c q).localState.inboxes
              (c q).localState.clock := by
          rw [← hinv.outLog_eq q a]
          exact hknown_pre q
        have htw := takeWhile_lt_prefix_tapeOutLog P q a (P.init q (inputs q))
          (c q).localState.inboxes (k := st.clock) hkp
        exact prefix_trans (prefix_map Prod.snd htw) (houtLog_min_mono q a st.clock)
    · rw [CrashFLP.Protocol.step_other _ _ _ hp] at hk ⊢
      exact prefix_trans (hinv.causal_prefix p q k hk) (houtLog_min_mono q p k)
  · intro p b
    by_cases hp : p = a
    · subst p
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      have hdec_lt : ∀ k < st.clock,
          tapeDecisionAt P a (P.init a (inputs a)) newInboxes k =
            tapeDecisionAt P a (P.init a (inputs a)) st.inboxes k := fun k hk =>
        tapeDecisionAt_of_prefix P a (P.init a (inputs a)) hpre_inboxes
          (by rw [hinv.len_eq a]; exact hk)
      have hdec_eq : tapeDecisionAt P a (P.init a (inputs a)) newInboxes st.clock =
          res.decision := by
        rw [tapeDecisionAt, hstate_at, hnew_at]
        rfl
      constructor
      · rintro (hprev | hnow)
        · obtain ⟨k, hk, hdk⟩ := (hinv.decided_iff a b).mp hprev
          exact ⟨k, Nat.lt_succ_of_lt hk, by rwa [hdec_lt k hk]⟩
        · exact ⟨st.clock, Nat.lt_succ_self _, by rwa [hdec_eq]⟩
      · rintro ⟨k, hk, hdk⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · left
          exact (hinv.decided_iff a b).mpr ⟨k, hlt, by rwa [← hdec_lt k hlt]⟩
        · right
          rwa [← hdec_eq]
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact hinv.decided_iff p b

private theorem simInv_state {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ) (t : Nat) :
    SimInv P inputs ((simProtocol P).state ((simProtocol P).initial inputs) σ t) := by
  induction t with
  | zero => exact simInv_initial P inputs
  | succ t ih =>
    rw [CrashFLP.Protocol.state_succ]
    exact simInv_step P inputs ih (hl t)

/-! ## 6. Monotonicity, infinite simulated history, and `SyncExecution` verification -/

private theorem simClock_mono {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (p : Fin n) :
    ((simProtocol P).state ((simProtocol P).initial inputs) σ t₁ p).localState.clock ≤
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t₂ p).localState.clock := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step u _ ih =>
    rw [CrashFLP.Protocol.state_succ]
    by_cases hp : p = (σ u).actor
    · subst hp
      rw [CrashFLP.Protocol.step_actor]
      exact ih.trans (Nat.le_succ _)
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact ih

private theorem simInboxes_mono {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (p : Fin n) :
    ((simProtocol P).state ((simProtocol P).initial inputs) σ t₁ p).localState.inboxes <+:
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t₂ p).localState.inboxes := by
  induction hle with
  | refl => exact prefix_refl _
  | @step u _ ih =>
    rw [CrashFLP.Protocol.state_succ]
    by_cases hp : p = (σ u).actor
    · subst hp
      rw [CrashFLP.Protocol.step_actor]
      exact prefix_trans ih (prefix_append_right _ _)
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact ih

private theorem simOutLog_mono {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (q p : Fin n) :
    ((simProtocol P).state ((simProtocol P).initial inputs) σ t₁ q).localState.outLog p <+:
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t₂ q).localState.outLog p := by
  induction hle with
  | refl => exact prefix_refl _
  | @step u _ ih =>
    rw [CrashFLP.Protocol.state_succ]
    by_cases hq : q = (σ u).actor
    · subst hq
      rw [CrashFLP.Protocol.step_actor]
      exact prefix_trans ih (prefix_append_right _ _)
    · rw [CrashFLP.Protocol.step_other _ _ _ hq]
      exact ih

private theorem simKnown_mono {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (p q : Fin n) :
    ((simProtocol P).state ((simProtocol P).initial inputs) σ t₁ p).localState.known q <+:
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t₂ p).localState.known q := by
  induction hle with
  | refl => exact prefix_refl _
  | @step u _ ih =>
    rw [CrashFLP.Protocol.state_succ]
    by_cases hp : p = (σ u).actor
    · subst hp
      rw [CrashFLP.Protocol.step_actor]
      dsimp only [simProtocol, simTransition]
      exact prefix_trans ih (updateKnown_prefix (simInv_state P inputs hl u) (hl u) q)
    · rw [CrashFLP.Protocol.step_other _ _ _ hp]
      exact ih

private theorem state_sent_persists {n : Nat} {M S : Type} (P : CrashFLP.Protocol n M S)
    (c : CrashFLP.Config n M S) (σ : CrashFLP.Protocol.Schedule n)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) {q : Fin n} {i : Nat} {msg : Fin n × M}
    (h : (P.state c σ t₁ q).sent[i]? = some msg) :
    (P.state c σ t₂ q).sent[i]? = some msg := by
  induction hle with
  | refl => exact h
  | @step u _ ih =>
    rw [CrashFLP.Protocol.state_succ]
    exact P.sent_persists ih (σ u)

private theorem state_sent_agree {n : Nat} {M S : Type} (P : CrashFLP.Protocol n M S)
    (c : CrashFLP.Config n M S) (σ : CrashFLP.Protocol.Schedule n)
    {t₁ t₂ : Nat} {q : Fin n} {i : Nat} {x y : Fin n × M}
    (h₁ : (P.state c σ t₁ q).sent[i]? = some x)
    (h₂ : (P.state c σ t₂ q).sent[i]? = some y) : x = y := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · have h := state_sent_persists P c σ hle h₁
    rw [h₂] at h
    exact (Option.some.inj h).symm
  · have h := state_sent_persists P c σ hle h₂
    rw [h₁] at h
    exact Option.some.inj h

private theorem correct_clock_unbounded {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n} {p : Fin n}
    (hc : CrashFLP.Protocol.Correct σ p) :
    ∀ k, ∃ t, k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock := by
  intro k
  induction k with
  | zero =>
    obtain ⟨u, _, hu⟩ := hc 0
    refine ⟨u + 1, ?_⟩
    rw [CrashFLP.Protocol.state_succ, ← hu, CrashFLP.Protocol.step_actor]
    dsimp only [simProtocol, simTransition]
    omega
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, htu, hu⟩ := hc t
    have hm := simClock_mono P inputs σ htu p
    refine ⟨u + 1, ?_⟩
    rw [CrashFLP.Protocol.state_succ, ← hu, CrashFLP.Protocol.step_actor]
    have hlt := ht.trans_le hm
    rw [← hu] at hlt
    exact Nat.succ_lt_succ hlt

private theorem correct_exists_step_after_clock {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n} {p : Fin n}
    (hc : CrashFLP.Protocol.Correct σ p) (t₀ k : Nat) :
    ∃ u ≥ t₀, (σ u).actor = p ∧
      k ≤ ((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.clock := by
  obtain ⟨t₁, ht₁⟩ := correct_clock_unbounded P inputs hc k
  obtain ⟨u, hu, hact⟩ := hc (max t₀ t₁)
  have ht0u : t₀ ≤ u := by omega
  have ht1u : t₁ ≤ u := by omega
  have hm := simClock_mono P inputs σ ht1u p
  exact ⟨u, ht0u, hact, by omega⟩

private theorem not_correct_clock_bounded {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) {p : Fin n}
    (hnc : ¬ CrashFLP.Protocol.Correct σ p) :
    ∃ L, (∀ t, ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock ≤ L) ∧
      (∃ t, ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock = L) := by
  have hstop : ∃ t₀, ∀ u ≥ t₀, (σ u).actor ≠ p := by
    by_contra hall
    apply hnc
    intro t
    by_contra hnone
    apply hall
    exact ⟨t, fun u hu heq => hnone ⟨u, hu, heq⟩⟩
  obtain ⟨t₀, ht₀⟩ := hstop
  refine ⟨((simProtocol P).state ((simProtocol P).initial inputs) σ t₀ p).localState.clock,
    ?_, ⟨t₀, rfl⟩⟩
  intro t
  by_cases hle : t ≤ t₀
  · exact simClock_mono P inputs σ hle p
  · have hge : t₀ ≤ t := Nat.le_of_not_ge hle
    have heq : ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock =
        ((simProtocol P).state ((simProtocol P).initial inputs) σ t₀ p).localState.clock := by
      clear hle
      induction hge with
      | refl => rfl
      | @step u htu ih =>
        rw [CrashFLP.Protocol.state_succ,
          CrashFLP.Protocol.step_other _ _ _ (Ne.symm (ht₀ u htu))]
        exact ih
    omega

private theorem exists_step_at_clock {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) :
    ∀ {t k : Nat},
      k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock →
      ∃ u < t, (σ u).actor = p ∧
        ((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.clock = k ∧
        ((simProtocol P).state ((simProtocol P).initial inputs) σ (u + 1) p).localState.clock = k + 1
  | 0, _, hk => by simp [CrashFLP.Protocol.initial, simProtocol] at hk
  | t + 1, k, hk => by
    by_cases hact : (σ t).actor = p
    · have hclk : ((simProtocol P).state ((simProtocol P).initial inputs) σ (t + 1) p).localState.clock =
          ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock + 1 := by
        rw [CrashFLP.Protocol.state_succ, ← hact, CrashFLP.Protocol.step_actor]
        rfl
      rw [hclk] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · obtain ⟨u, hut, huact, huc, huc'⟩ := exists_step_at_clock P inputs σ p hlt
        exact ⟨u, by omega, huact, huc, huc'⟩
      · exact ⟨t, by omega, hact, heq.symm, by rw [hclk, heq]⟩
    · have hclk : ((simProtocol P).state ((simProtocol P).initial inputs) σ (t + 1) p).localState.clock =
          ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock := by
        rw [CrashFLP.Protocol.state_succ,
          CrashFLP.Protocol.step_other _ _ _ (Ne.symm hact)]
      rw [hclk] at hk
      obtain ⟨u, hut, huact, huc, huc'⟩ := exists_step_at_clock P inputs σ p hk
      exact ⟨u, by omega, huact, huc, huc'⟩

/-- Stop boundary extracted from an asynchronous schedule `σ`: `none` if `p`
takes infinitely many steps, and `some L` (its final logical clock) otherwise. -/
noncomputable def simStopAfter {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) : Option Nat := by
  classical
  exact if h : CrashFLP.Protocol.Correct σ p then
    none
  else
    some (Classical.choose (not_correct_clock_bounded P inputs σ h))

private theorem simStopAfter_eq_none_iff {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) :
    simStopAfter P inputs σ p = none ↔ CrashFLP.Protocol.Correct σ p := by
  classical
  unfold simStopAfter
  by_cases h : CrashFLP.Protocol.Correct σ p <;> simp [h]

private theorem live_iff_exists_clock {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) (k : Nat) :
    Live (simStopAfter P inputs σ) p k ↔
      ∃ t, k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock := by
  classical
  unfold Live simStopAfter
  by_cases h : CrashFLP.Protocol.Correct σ p
  · simp [h]
    exact correct_clock_unbounded P inputs h k
  · simp only [dite_eq_right h]
    have hspec := Classical.choose_spec (not_correct_clock_bounded P inputs σ h)
    constructor
    · intro hk
      obtain ⟨t, ht⟩ := hspec.2
      exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩
      have hle := hspec.1 t
      omega

private theorem simStopAfter_oneStop {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hos : CrashFLP.Protocol.OneStop σ) :
    SyncOneStop (simStopAfter P inputs σ) := by
  obtain ⟨omitted, hom⟩ := hos
  exact ⟨omitted, fun p hp => (simStopAfter_eq_none_iff P inputs σ p).mpr (hom p hp)⟩

/-- Live-step inbox of `p` at step `k` read from the append-only simulated tape. -/
noncomputable def simLiveInbox {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) (k : Nat) :
    List (Fin n × M) := by
  classical
  exact if h : ∃ t, k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock then
    (((simProtocol P).state ((simProtocol P).initial inputs) σ (Classical.choose h) p).localState.inboxes)[k]?.getD []
  else
    []

private theorem inboxes_getElem?_eq_simLiveInbox {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    {t : Nat} {p : Fin n} {k : Nat}
    (hk : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock) :
    (((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes)[k]? =
      some (simLiveInbox P inputs σ p k) := by
  classical
  have hex : ∃ u, k < ((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.clock :=
    ⟨t, hk⟩
  unfold simLiveInbox
  rw [dite_eq_left hex]
  let u := Classical.choose hex
  have hu : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.clock :=
    Classical.choose_spec hex
  have hlen_t : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes.length := by
    rw [(simInv_state P inputs hl t).len_eq p]; exact hk
  have hlen_u : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.inboxes.length := by
    rw [(simInv_state P inputs hl u).len_eq p]; exact hu
  have heq : (((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes)[k]? =
      (((simProtocol P).state ((simProtocol P).initial inputs) σ u p).localState.inboxes)[k]? := by
    rcases Nat.le_total t u with htu | hut
    · exact (prefix_getElem?_eq (simInboxes_mono P inputs σ htu p) hlen_t).symm
    · exact prefix_getElem?_eq (simInboxes_mono P inputs σ hut p) hlen_u
  rw [heq, List.getElem?_eq_getElem hlen_u]
  rfl

/-- Full delivery schedule `simArrivals`: uses the simulated inbox at every live
step, and delivers all remaining and subsequent channel traffic in causal FIFO
order after a stopped process ceases taking local steps. -/
noncomputable def simArrivals {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) (k : Nat) :
    List (Fin n × M) :=
  match simStopAfter P inputs σ p with
  | none => simLiveInbox P inputs σ p k
  | some L =>
    if k < L then
      simLiveInbox P inputs σ p k
    else if k = L then
      gatherWire fun q =>
        ((sentOnWirePrefix P inputs (simStopAfter P inputs σ)
            (simLiveInbox P inputs σ) q p L).map Prod.snd).drop
          (deliveredOnWirePrefix (simLiveInbox P inputs σ) q p L).length
    else
      gatherWire fun q =>
        (sentOnWireAt P inputs (simStopAfter P inputs σ)
          (simLiveInbox P inputs σ) q p (k - 1)).map Prod.snd

private theorem simArrivals_eq_live {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) {k : Nat}
    (hlive : Live (simStopAfter P inputs σ) p k) :
    simArrivals P inputs σ p k = simLiveInbox P inputs σ p k := by
  unfold simArrivals
  unfold Live at hlive
  cases h : simStopAfter P inputs σ p with
  | none => rfl
  | some L =>
    rw [h] at hlive
    simp [hlive]

private theorem syncState_simArrivals_eq_live {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) :
    ∀ {k : Nat}, (∀ i < k, Live (simStopAfter P inputs σ) p i) →
      syncState P inputs (simArrivals P inputs σ) p k =
        syncState P inputs (simLiveInbox P inputs σ) p k
  | 0, _ => rfl
  | k + 1, hall => by
    rw [syncState, syncState,
      syncState_simArrivals_eq_live P inputs σ p (k := k) (fun i hi => hall i (by omega)),
      simArrivals_eq_live P inputs σ p (hall k (by omega))]

private theorem syncStepSends_simArrivals_eq_live {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (p : Fin n) (k : Nat) :
    syncStepSends P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) p k =
      syncStepSends P inputs (simStopAfter P inputs σ) (simLiveInbox P inputs σ) p k := by
  unfold syncStepSends
  cases h : simStopAfter P inputs σ p with
  | none =>
    have hlive : ∀ i, Live (simStopAfter P inputs σ) p i := fun _ => by simp [Live, h]
    rw [syncState_simArrivals_eq_live P inputs σ p (fun i _ => hlive i),
      simArrivals_eq_live P inputs σ p (hlive k)]
  | some L =>
    by_cases hk : k < L
    · have hlive : ∀ i ≤ k, Live (simStopAfter P inputs σ) p i := fun i hi => by
        simp [Live, h]; omega
      simp only [ite_eq_left hk]
      rw [syncState_simArrivals_eq_live P inputs σ p (fun i hi => hlive i (Nat.le_of_lt hi)),
        simArrivals_eq_live P inputs σ p (hlive k (Nat.le_refl k))]
    · simp only [ite_eq_right hk]

private theorem sentOnWireAt_simArrivals_eq_live {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n) (q p : Fin n) (k : Nat) :
    sentOnWireAt P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k =
      sentOnWireAt P inputs (simStopAfter P inputs σ) (simLiveInbox P inputs σ) q p k := by
  simp only [sentOnWireAt, syncStepSends_simArrivals_eq_live]

private theorem sentOnWirePrefix_simArrivals_eq_live {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    (q p : Fin n) :
    ∀ k, sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k =
      sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simLiveInbox P inputs σ) q p k
  | 0 => rfl
  | k + 1 => by
    simp only [sentOnWirePrefix, sentOnWirePrefix_simArrivals_eq_live P inputs σ q p k,
      sentOnWireAt_simArrivals_eq_live]

private theorem deliveredOnWirePrefix_simArrivals_eq_live_of_le {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    (q p : Fin n) {L : Nat} (hstop : simStopAfter P inputs σ p = some L) :
    ∀ {k : Nat}, k ≤ L →
      deliveredOnWirePrefix (simArrivals P inputs σ) q p k =
        deliveredOnWirePrefix (simLiveInbox P inputs σ) q p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlive : Live (simStopAfter P inputs σ) p k := by simp [Live, hstop]; omega
    simp only [deliveredOnWirePrefix,
      deliveredOnWirePrefix_simArrivals_eq_live_of_le P inputs σ q p hstop (Nat.le_of_succ_le hk),
      simArrivals_eq_live P inputs σ p hlive]

private theorem tapeState_eq_syncState {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (t : Nat) (p : Fin n) :
    ∀ {k : Nat}, k ≤ ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock →
      tapeState P p (P.init p (inputs p))
        ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes k =
      syncState P inputs (simArrivals P inputs σ) p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock :=
      Nat.lt_of_succ_le hk
    have hlive : Live (simStopAfter P inputs σ) p k :=
      (live_iff_exists_clock P inputs σ p k).mpr ⟨t, hlt⟩
    simp only [tapeState, syncState,
      tapeState_eq_syncState P inputs hl t p (Nat.le_of_lt hlt),
      inboxes_getElem?_eq_simLiveInbox P inputs hl hlt, Option.getD_some,
      simArrivals_eq_live P inputs σ p hlive]

private theorem tapeSendsAt_eq_syncStepSends {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (t : Nat) (p : Fin n) {k : Nat}
    (hk : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock) :
    tapeSendsAt P p (P.init p (inputs p))
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes k =
    syncStepSends P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) p k := by
  have hlive : Live (simStopAfter P inputs σ) p k :=
    (live_iff_exists_clock P inputs σ p k).mpr ⟨t, hk⟩
  have hst := tapeState_eq_syncState P inputs hl t p (Nat.le_of_lt hk)
  have hib := inboxes_getElem?_eq_simLiveInbox P inputs hl hk
  have harr := simArrivals_eq_live P inputs σ p hlive
  unfold tapeSendsAt syncStepSends
  cases hstop : simStopAfter P inputs σ p with
  | none =>
    simp only [hst, hib, Option.getD_some, harr]
  | some L =>
    have hkL : k < L := by simpa [Live, hstop] using hlive
    simp only [ite_eq_left hkL, hst, hib, Option.getD_some, harr]

private theorem tapeDecisionAt_eq_syncStepDecision {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (t : Nat) (p : Fin n) {k : Nat}
    (hk : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock) :
    tapeDecisionAt P p (P.init p (inputs p))
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes k =
    syncStepDecision P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) p k := by
  have hlive : Live (simStopAfter P inputs σ) p k :=
    (live_iff_exists_clock P inputs σ p k).mpr ⟨t, hk⟩
  have hst := tapeState_eq_syncState P inputs hl t p (Nat.le_of_lt hk)
  have hib := inboxes_getElem?_eq_simLiveInbox P inputs hl hk
  have harr := simArrivals_eq_live P inputs σ p hlive
  unfold tapeDecisionAt syncStepDecision
  cases hstop : simStopAfter P inputs σ p with
  | none =>
    simp only [hst, hib, Option.getD_some, harr]
  | some L =>
    have hkL : k < L := by simpa [Live, hstop] using hlive
    simp only [ite_eq_left hkL, hst, hib, Option.getD_some, harr]

private theorem tapeOutLog_eq_sentOnWirePrefix {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (t : Nat) (q p : Fin n) :
    ∀ {k : Nat}, k ≤ ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.clock →
      tapeOutLog P q p (P.init q (inputs q))
        ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.inboxes k =
      sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.clock :=
      Nat.lt_of_succ_le hk
    simp only [tapeOutLog, sentOnWirePrefix, sentOnWireAt,
      tapeOutLog_eq_sentOnWirePrefix P inputs hl t q p (Nat.le_of_lt hlt),
      tapeSendsAt_eq_syncStepSends P inputs hl t q hlt]

private theorem tapeDelivered_eq_deliveredOnWirePrefix {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (t : Nat) (q p : Fin n) :
    ∀ {k : Nat}, k ≤ ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock →
      tapeDelivered q
        ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.inboxes k =
      deliveredOnWirePrefix (simArrivals P inputs σ) q p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).localState.clock :=
      Nat.lt_of_succ_le hk
    have hlive : Live (simStopAfter P inputs σ) p k :=
      (live_iff_exists_clock P inputs σ p k).mpr ⟨t, hlt⟩
    simp only [tapeDelivered, deliveredOnWirePrefix,
      tapeDelivered_eq_deliveredOnWirePrefix P inputs hl t q p (Nat.le_of_lt hlt),
      inboxes_getElem?_eq_simLiveInbox P inputs hl hlt, Option.getD_some,
      simArrivals_eq_live P inputs σ p hlive]

private theorem simArrivals_causalFIFO_live {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (q p : Fin n) {k : Nat} (hlive : Live (simStopAfter P inputs σ) p k) :
    deliveredOnWirePrefix (simArrivals P inputs σ) q p (k + 1) <+:
      (sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k).map
        Prod.snd := by
  obtain ⟨t, ht⟩ := (live_iff_exists_clock P inputs σ p k).mp hlive
  rw [← tapeDelivered_eq_deliveredOnWirePrefix P inputs hl t q p (Nat.succ_le_of_lt ht)]
  have hcp := (simInv_state P inputs hl t).causal_prefix p q k ht
  have hmin_le_q : min k ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.clock ≤
      ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.clock := by omega
  have hmin_le_k : min k ((simProtocol P).state ((simProtocol P).initial inputs) σ t q).localState.clock ≤
      k := by omega
  rw [tapeOutLog_eq_sentOnWirePrefix P inputs hl t q p hmin_le_q] at hcp
  exact prefix_trans hcp
    (prefix_map Prod.snd (sentOnWirePrefix_mono P inputs (simStopAfter P inputs σ)
      (simArrivals P inputs σ) q p hmin_le_k))

private theorem simArrivals_postStop_eq {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (q p : Fin n) {L : Nat} (hstop : simStopAfter P inputs σ p = some L) :
    ∀ {k : Nat}, L ≤ k →
      deliveredOnWirePrefix (simArrivals P inputs σ) q p (k + 1) =
        (sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k).map
          Prod.snd := by
  intro k hk
  induction hk with
  | refl =>
    have hpreL : deliveredOnWirePrefix (simArrivals P inputs σ) q p L <+:
        (sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p L).map
          Prod.snd := by
      cases L with
      | zero => exact prefix_refl []
      | succ L' =>
        have hlive : Live (simStopAfter P inputs σ) p L' := by simp [Live, hstop]
        exact prefix_trans (simArrivals_causalFIFO_live P inputs hl q p hlive)
          (prefix_map Prod.snd (sentOnWirePrefix_mono P inputs (simStopAfter P inputs σ)
            (simArrivals P inputs σ) q p (Nat.le_succ L')))
    have harrL : simArrivals P inputs σ p L =
        gatherWire fun r =>
          ((sentOnWirePrefix P inputs (simStopAfter P inputs σ)
              (simLiveInbox P inputs σ) r p L).map Prod.snd).drop
            (deliveredOnWirePrefix (simLiveInbox P inputs σ) r p L).length := by
      simp [simArrivals, hstop]
    simp only [deliveredOnWirePrefix, harrL, projWire_gatherWire,
      ← sentOnWirePrefix_simArrivals_eq_live P inputs σ q p L,
      ← deliveredOnWirePrefix_simArrivals_eq_live_of_le P inputs σ q p hstop (Nat.le_refl L)]
    exact append_drop_of_prefix hpreL
  | @step k hLk ih =>
    have hlt := Nat.lt_succ_of_le hLk
    have hnot_lt : ¬ k + 1 < L := Nat.not_lt.mpr hlt.le
    have hne : k + 1 ≠ L := hlt.ne.symm
    have hsub : k + 1 - 1 = k := by omega
    have harr : simArrivals P inputs σ p (k + 1) =
        gatherWire fun r =>
          (sentOnWireAt P inputs (simStopAfter P inputs σ)
            (simLiveInbox P inputs σ) r p k).map Prod.snd := by
      simp [simArrivals, hstop, hnot_lt, hne, hsub]
    rw [deliveredOnWirePrefix, ih, harr, projWire_gatherWire,
      ← sentOnWireAt_simArrivals_eq_live P inputs σ q p k, sentOnWirePrefix, List.map_append]

private theorem simArrivals_causalFIFO {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (hl : (simProtocol P).Legal ((simProtocol P).initial inputs) σ)
    (q p : Fin n) (k : Nat) :
    deliveredOnWirePrefix (simArrivals P inputs σ) q p (k + 1) <+:
      (sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p k).map
        Prod.snd := by
  cases hstop : simStopAfter P inputs σ p with
  | none =>
    exact simArrivals_causalFIFO_live P inputs hl q p (by simp [Live, hstop])
  | some L =>
    by_cases hk : k < L
    · exact simArrivals_causalFIFO_live P inputs hl q p (by simp [Live, hstop, hk])
    · rw [simArrivals_postStop_eq P inputs hl q p hstop (Nat.le_of_not_gt hk)]

private theorem simArrivals_eventualDelivery {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (ha : (simProtocol P).Admissible ((simProtocol P).initial inputs) σ)
    (q p : Fin n) (t : Nat) :
    ∃ u, (sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p t).length ≤
      (deliveredOnWirePrefix (simArrivals P inputs σ) q p u).length := by
  cases hstop_p : simStopAfter P inputs σ p with
  | some L =>
    refine ⟨max t L + 1, ?_⟩
    rw [simArrivals_postStop_eq P inputs ha.legal q p hstop_p (by omega), List.length_map]
    exact prefix_length_le (sentOnWirePrefix_mono P inputs (simStopAfter P inputs σ)
      (simArrivals P inputs σ) q p (by omega))
  | none =>
    have hcp : CrashFLP.Protocol.Correct σ p :=
      (simStopAfter_eq_none_iff P inputs σ p).mp hstop_p
    let m : Nat := match simStopAfter P inputs σ q with
      | none => t
      | some Lq => min t Lq
    have hsent_eq : sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p t =
        sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p m := by
      dsimp only [m]
      cases hsq : simStopAfter P inputs σ q with
      | none => rfl
      | some Lq =>
        change _ = sentOnWirePrefix P inputs (simStopAfter P inputs σ)
          (simArrivals P inputs σ) q p (min t Lq)
        by_cases hle : Lq ≤ t
        · have hmin : min t Lq = Lq := by omega
          rw [hmin]
          exact sentOnWirePrefix_eq_of_stopped P inputs (simStopAfter P inputs σ)
            (simArrivals P inputs σ) q p hsq hle
        · have hmin : min t Lq = t := by omega
          rw [hmin]
    have hlive_lt : ∀ i < m, Live (simStopAfter P inputs σ) q i := by
      intro i hi
      dsimp only [m] at hi
      unfold Live
      cases hsq : simStopAfter P inputs σ q with
      | none => trivial
      | some Lq =>
        rw [hsq] at hi
        exact hi.trans_le (Nat.min_le_right _ _)
    rw [hsent_eq]
    cases hm : m with
    | zero => exact ⟨0, by simp [sentOnWirePrefix]⟩
    | succ ks =>
      have hlive_ks : Live (simStopAfter P inputs σ) q ks :=
        hlive_lt ks (by omega)
      obtain ⟨t₀, ht₀⟩ := (live_iff_exists_clock P inputs σ q ks).mp hlive_ks
      obtain ⟨t_send, _, hq_act, _, hq_clk1⟩ :=
        exists_step_at_clock P inputs σ q ht₀
      let simSt := (simProtocol P).state ((simProtocol P).initial inputs) σ
      let snap := (simSt (t_send + 1) q).localState.outLog p
      have hsnap_eq : snap =
          sentOnWirePrefix P inputs (simStopAfter P inputs σ) (simArrivals P inputs σ) q p (ks + 1) := by
        dsimp only [snap]
        rw [(simInv_state P inputs ha.legal (t_send + 1)).outLog_eq q p, hq_clk1]
        exact tapeOutLog_eq_sentOnWirePrefix P inputs ha.legal (t_send + 1) q p
          (by rw [hq_clk1])
      obtain ⟨idx, hsent_idx⟩ : ∃ idx, (simSt (t_send + 1) q).sent[idx]? = some (p, snap) := by
        dsimp only [simSt, snap]
        rw [CrashFLP.Protocol.state_succ]
        exact step_emits_outLog P _ (σ t_send) hq_act p
      obtain ⟨u_deliv, hu_deliv⟩ :=
        (simProtocol P).sent_to_correct_is_delivered ha.deliveryFair hcp (m := ⟨q, idx⟩) hsent_idx
      have hen_u : (σ u_deliv).Enabled (simSt u_deliv) := ha.legal u_deliv
      rw [hu_deliv] at hen_u
      obtain ⟨pay, hpend, _⟩ := hen_u
      have hpair : (p, pay) = (p, snap) :=
        state_sent_agree (simProtocol P) _ σ hpend hsent_idx
      have hpay : pay = snap := by simpa using hpair
      subst hpay
      have hrecv : CrashFLP.Protocol.received (simSt u_deliv) ⟨p, some ⟨q, idx⟩⟩ = some (q, snap) := by
        simp [CrashFLP.Protocol.received, hpend]
      have hlen_deliv : snap.length ≤ ((simSt (u_deliv + 1) p).localState.known q).length := by
        have hstep : simSt (u_deliv + 1) p =
            (simProtocol P).step (simSt u_deliv) ⟨p, some ⟨q, idx⟩⟩ p := by
          dsimp only [simSt]
          rw [CrashFLP.Protocol.state_succ, hu_deliv]
        rw [hstep]
        change snap.length ≤
          (((simProtocol P).step (simSt u_deliv) (CrashFLP.Event.mk p (some ⟨q, idx⟩))
            (CrashFLP.Event.mk p (some ⟨q, idx⟩)).actor).localState.known q).length
        rw [CrashFLP.Protocol.step_actor]
        dsimp only [simProtocol, simTransition]
        rw [hrecv]
        exact length_le_updateKnown_self _ q snap
      obtain ⟨u_big, hu_ge, hp_act, hkr_ge⟩ :=
        correct_exists_step_after_clock P inputs hcp (u_deliv + 1) (ks + 1)
      let kr := (simSt u_big p).localState.clock
      have hkr_succ : (simSt (u_big + 1) p).localState.clock = kr + 1 := by
        dsimp only [simSt, kr]
        rw [CrashFLP.Protocol.state_succ, ← hp_act, CrashFLP.Protocol.step_actor]
        rfl
      let known_big := (simSt (u_big + 1) p).localState.known q
      have hlen_big : snap.length ≤ known_big.length :=
        Nat.le_trans hlen_deliv
          (prefix_length_le (simKnown_mono P inputs ha.legal (by omega) p q))
      have hsnap_pre_max : snap <+: (simSt (max (t_send + 1) (u_big + 1)) q).localState.outLog p :=
        simOutLog_mono P inputs σ (by omega) q p
      have hknown_pre_max : known_big <+:
          (simSt (max (t_send + 1) (u_big + 1)) q).localState.outLog p :=
        prefix_trans ((simInv_state P inputs ha.legal (u_big + 1)).known_prefix p q)
          (simOutLog_mono P inputs σ (by omega) q p)
      have hsnap_pre_known : snap <+: known_big :=
        prefix_of_prefix_of_length_le hsnap_pre_max hknown_pre_max hlen_big
      have hsnap_tags : ∀ tm ∈ snap, decide (tm.1 < kr) = true := by
        intro tm htm
        rw [hsnap_eq] at htm
        have hlt := sentOnWirePrefix_tag_lt P inputs (simStopAfter P inputs σ)
          (simArrivals P inputs σ) q p (ks + 1) htm
        have hlt' : tm.1 < kr := hlt.trans_le hkr_ge
        simp [hlt']
      rcases hsnap_pre_known with ⟨rest, hrest⟩
      have htw_len : snap.length ≤
          (known_big.takeWhile (fun tm => decide (tm.1 < kr))).length := by
        rw [← hrest, takeWhile_append_of_all _ hsnap_tags, List.length_append]
        omega
      have htake_big : known_big.take ((simSt (u_big + 1) p).localState.cursor q) =
          known_big.takeWhile (fun tm => decide (tm.1 < kr)) := by
        dsimp only [known_big, simSt, kr]
        rw [CrashFLP.Protocol.state_succ]
        exact step_take_cursor_eq_takeWhile P (simInv_state P inputs ha.legal u_big)
          (ha.legal u_big) hp_act q
      have hdeliv_big : deliveredOnWirePrefix (simArrivals P inputs σ) q p (kr + 1) =
          (known_big.takeWhile (fun tm => decide (tm.1 < kr))).map Prod.snd := by
        rw [← tapeDelivered_eq_deliveredOnWirePrefix P inputs ha.legal (u_big + 1) q p
          (by rw [hkr_succ])]
        have hdeq := (simInv_state P inputs ha.legal (u_big + 1)).delivered_eq p q
        rw [hkr_succ] at hdeq
        rw [hdeq, htake_big]
      refine ⟨kr + 1, ?_⟩
      rw [← hsnap_eq, hdeliv_big, List.length_map]
      exact htw_len

/-- Construct a verified independent `SyncExecution` of `P` from any admissible
asynchronous `CrashFLP` execution of `simProtocol P`. -/
noncomputable def simExecution {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) (σ : CrashFLP.Protocol.Schedule n)
    (ha : (simProtocol P).Admissible ((simProtocol P).initial inputs) σ) :
    SyncExecution P where
  inputs := inputs
  stopAfter := simStopAfter P inputs σ
  arrivals := simArrivals P inputs σ
  oneStop := simStopAfter_oneStop P inputs ha.oneStop
  causalFIFO := simArrivals_causalFIFO P inputs ha.legal
  eventualDelivery := simArrivals_eventualDelivery P inputs ha

private theorem simExecution_decision_of_decided {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (ha : (simProtocol P).Admissible ((simProtocol P).initial inputs) σ)
    {t : Nat} {p : Fin n} {b : Bool}
    (hd : ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).decided b) :
    ∃ k, syncStepDecision P (simExecution P inputs σ ha).inputs
      (simExecution P inputs σ ha).stopAfter
      (simExecution P inputs σ ha).arrivals p k = some b := by
  obtain ⟨k, hk, hdk⟩ := ((simInv_state P inputs ha.legal t).decided_iff p b).mp hd
  refine ⟨k, ?_⟩
  simpa [simExecution] using (tapeDecisionAt_eq_syncStepDecision P inputs ha.legal t p hk).symm.trans hdk

private theorem simExecution_decided_of_decision {n : Nat} {M S : Type} (P : SyncProtocol n M S)
    (inputs : Fin n → Bool) {σ : CrashFLP.Protocol.Schedule n}
    (ha : (simProtocol P).Admissible ((simProtocol P).initial inputs) σ)
    {p : Fin n} {k : Nat} {b : Bool}
    (hd : syncStepDecision P (simExecution P inputs σ ha).inputs
      (simExecution P inputs σ ha).stopAfter
      (simExecution P inputs σ ha).arrivals p k = some b) :
    ∃ t, ((simProtocol P).state ((simProtocol P).initial inputs) σ t p).decided b := by
  have hlive : Live (simStopAfter P inputs σ) p k := by
    unfold Live
    cases hstop : simStopAfter P inputs σ p with
    | none => trivial
    | some L =>
      by_contra hnot
      simp [simExecution, syncStepDecision, hstop, hnot] at hd
  obtain ⟨t, ht⟩ := (live_iff_exists_clock P inputs σ p k).mp hlive
  refine ⟨t, ((simInv_state P inputs ha.legal t).decided_iff p b).mpr ⟨k, ht, ?_⟩⟩
  simpa [simExecution] using (tapeDecisionAt_eq_syncStepDecision P inputs ha.legal t p ht).trans hd

/-! ## 7. Structural closure from finite reachable prefixes and impossibility -/

private theorem exists_correct_of_oneStop {n : Nat} (hn : 2 ≤ n)
    {stopAfter : Fin n → Option Nat} (h : SyncOneStop stopAfter) :
    ∃ p : Fin n, stopAfter p = none := by
  obtain ⟨omitted, hom⟩ := h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  by_cases ha : some a = omitted
  · refine ⟨b, hom b ?_⟩
    rw [← ha]
    intro heq
    have hba : b = a := by simpa using heq
    have hval : (1 : Nat) = 0 := congrArg Fin.val hba
    omega
  · exact ⟨a, hom a ha⟩

/-- Structural closure of uniform agreement from finite reachable simulator
prefixes by extension to an admissible asynchronous schedule. -/
private theorem sim_agreement {n : Nat} {M S : Type} (hn : 2 ≤ n) (P : SyncProtocol n M S)
    (hagree : SyncUniformAgreement P) :
    (simProtocol P).Agreement := by
  intro inputs c hr b₁ b₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  obtain ⟨es, hes⟩ := hr
  obtain ⟨σ, hσ, _⟩ := (simProtocol P).admissible_omitting hn c ⟨0, by omega⟩
  let τ := CrashFLP.Protocol.Schedule.prepend es σ
  have ha : (simProtocol P).Admissible ((simProtocol P).initial inputs) τ :=
    (simProtocol P).prepend_admissible hes hσ
  have hst : (simProtocol P).state ((simProtocol P).initial inputs) τ es.length = c := by
    simpa [τ] using (simProtocol P).prepend_state hes σ 0
  obtain ⟨k₁, hk₁⟩ := simExecution_decision_of_decided P inputs ha (hst.symm ▸ hp₁)
  obtain ⟨k₂, hk₂⟩ := simExecution_decision_of_decided P inputs ha (hst.symm ▸ hp₂)
  exact hagree (simExecution P inputs τ ha) p₁ p₂ k₁ k₂ b₁ b₂ hk₁ hk₂

/-- Nontriviality of the simulator protocol from unanimity and correct-process
termination on uniform-input admissible extensions. -/
private theorem sim_nontrivial {n : Nat} {M S : Type} (hn : 2 ≤ n) (P : SyncProtocol n M S)
    (hun : SyncUnanimity P) (hterm : SyncTermination P) :
    ∀ b, ∃ inputs, (simProtocol P).CanDecide ((simProtocol P).initial inputs) b := by
  intro b
  let inputs : Fin n → Bool := fun _ => b
  obtain ⟨σ, ha, _⟩ :=
    (simProtocol P).admissible_omitting hn ((simProtocol P).initial inputs) ⟨0, by omega⟩
  let E := simExecution P inputs σ ha
  obtain ⟨p, hp⟩ := exists_correct_of_oneStop hn E.oneStop
  obtain ⟨k, b', hb'⟩ := hterm E p hp
  have hbb : b' = b := hun E b (fun _ => rfl) p k b' hb'
  subst hbb
  obtain ⟨t, ht⟩ := simExecution_decided_of_decision P inputs ha hb'
  exact ⟨inputs, (simProtocol P).state ((simProtocol P).initial inputs) σ t,
    ⟨σ.prefix t, CrashFLP.Protocol.Legal.finiteRun _ ha.legal t⟩, ⟨p, ht⟩⟩

/-- Any protocol satisfying uniform agreement (including pre-crash decisions),
unanimity, and correct-process termination would yield an admissible 1-stop
synchronous-processor FIFO execution in which no process ever decides. -/
theorem sync_fifo_one_stop_no_decision {n : Nat} {M S : Type} (hn : 2 ≤ n)
    (P : SyncProtocol n M S) (hagree : SyncUniformAgreement P)
    (hun : SyncUnanimity P) (hterm : SyncTermination P) :
    ∃ E : SyncExecution P, ∀ p k b,
      syncStepDecision P E.inputs E.stopAfter E.arrivals p k ≠ some b := by
  have pc : (simProtocol P).PartialCorrect :=
    ⟨sim_agreement hn P hagree, sim_nontrivial hn P hun hterm⟩
  obtain ⟨inputs, σ, ha, hnodec⟩ := (simProtocol P).asynchronous_crash_flp hn pc
  refine ⟨simExecution P inputs σ ha, ?_⟩
  intro p k b hdec
  obtain ⟨t, ht⟩ := simExecution_decided_of_decision P inputs ha hdec
  exact hnodec t b ⟨p, ht⟩

/-- **Impossibility of 1-stop binary consensus with synchronous process steps and
reliable asynchronous directed FIFO channels** (Dolev–Dwork–Stockmeyer,
Theorem 10; via Jennifer Lundelius Welch, *Simulating Synchronous Processors*,
and unordered `CrashFLP.Protocol.asynchronous_crash_flp`). -/
theorem no_one_stop_consensus {n : Nat} {M S : Type} (hn : 2 ≤ n)
    (P : SyncProtocol n M S) :
    ¬ SolvesSyncFIFOConsensus P := by
  intro hsol
  obtain ⟨E, hnodec⟩ :=
    sync_fifo_one_stop_no_decision hn P hsol.agreement hsol.unanimity hsol.termination
  obtain ⟨p, hp⟩ := exists_correct_of_oneStop hn E.oneStop
  obtain ⟨k, b, hb⟩ := hsol.termination E p hp
  exact hnodec p k b hb

end DistributedAlgorithms.IOA.SynchronousStepsAsyncConsensus
