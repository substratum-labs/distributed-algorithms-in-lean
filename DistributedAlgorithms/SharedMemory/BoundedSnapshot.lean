import DistributedAlgorithms.SharedMemory.BoundedSnapshot.PairWindow
import DistributedAlgorithms.SharedMemory.FourTagSnapshot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# Atomic snapshots with bounded registers

Each writer owns one publication register containing its value, a saved
snapshot, a toggle and handshake bits. Each scanner maintains separate
probe bits. Reads and writes of these bits are distinct primitive
operations. A stable pair of collects gives a cut directly; a repeated
movement detection uses a saved snapshot computed within the current
scan. The development proves linearizability, wait-freedom and bounds
on the actual operations of every execution.
-/

namespace DistributedAlgorithms.SharedMemory.BoundedSnapshot

/-! ### Finite-Index Helpers -/

/-- Pointwise function update on a finite index type. -/
def updateAt {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem updateAt_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    updateAt f a b a = b := by
  simp [updateAt]

@[simp] theorem updateAt_ne {α β : Type} [DecidableEq α] (f : α → β) (a x : α) (b : β)
    (h : x ≠ a) : updateAt f a b x = f x := by
  simp [updateAt, h]

/-- Inspect indices `0, 1, ..., k - 1` of `Fin n` in index order and return the first
index satisfying `pred`. -/
def firstFinAux {n : Nat} : (k : Nat) → k ≤ n → (Fin n → Bool) → Option (Fin n)
  | 0, _, _ => none
  | k + 1, hk, pred =>
    match firstFinAux k (Nat.le_of_succ_le hk) pred with
    | some idx => some idx
    | none => if pred ⟨k, hk⟩ = true then some ⟨k, hk⟩ else none

/-- Return the least index `w : Fin n` with `pred w = true`, if any. -/
def firstFin {n : Nat} (pred : Fin n → Bool) : Option (Fin n) :=
  firstFinAux n (Nat.le_refl n) pred

theorem firstFinAux_eq_none {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (pred : Fin n → Bool),
      firstFinAux k hk pred = none ↔ ∀ j : Fin n, j.val < k → pred j = false
  | 0, _, _ => by
    constructor
    · intro _ j hj
      omega
    · intro _
      rfl
  | k + 1, hk, pred => by
    constructor
    · intro h j hj
      unfold firstFinAux at h
      cases hprev : firstFinAux k (Nat.le_of_succ_le hk) pred with
      | some prev =>
        rw [hprev] at h
        dsimp only at h
        cases h
      | none =>
        rw [hprev] at h
        dsimp only at h
        by_cases hp : pred ⟨k, hk⟩ = true
        · rw [ite_eq_left hp] at h
          cases h
        · by_cases hlt : j.val < k
          · exact (firstFinAux_eq_none k (Nat.le_of_succ_le hk) pred).mp hprev j hlt
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by change j.val = k; omega)
            rw [hjeq]
            cases hval : pred ⟨k, hk⟩ with
            | false => rfl
            | true => exact False.elim (hp hval)
    · intro hall
      unfold firstFinAux
      have hprev : firstFinAux k (Nat.le_of_succ_le hk) pred = none :=
        (firstFinAux_eq_none k (Nat.le_of_succ_le hk) pred).mpr
          (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      rw [hprev]
      dsimp only
      have hkfalse : pred ⟨k, hk⟩ = false := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
      have hnot : pred ⟨k, hk⟩ ≠ true := by
        rw [hkfalse]
        decide
      rw [ite_eq_right hnot]

theorem firstFinAux_eq_some {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (pred : Fin n → Bool) (idx : Fin n),
      firstFinAux k hk pred = some idx →
      idx.val < k ∧ pred idx = true ∧ ∀ j : Fin n, j.val < idx.val → pred j = false
  | 0, _, _, _, h => by cases h
  | k + 1, hk, pred, idx, h => by
    unfold firstFinAux at h
    cases hprev : firstFinAux k (Nat.le_of_succ_le hk) pred with
    | some prev =>
      rw [hprev] at h
      dsimp only at h
      have heq : prev = idx := Option.some.inj h
      subst heq
      have ⟨hlt, hpred, hmin⟩ :=
        firstFinAux_eq_some k (Nat.le_of_succ_le hk) pred prev hprev
      exact ⟨Nat.lt_succ_of_lt hlt, hpred, hmin⟩
    | none =>
      rw [hprev] at h
      dsimp only at h
      by_cases hp : pred ⟨k, hk⟩ = true
      · rw [ite_eq_left hp] at h
        have heq : (⟨k, hk⟩ : Fin n) = idx := Option.some.inj h
        subst heq
        refine ⟨Nat.lt_succ_self k, hp, ?_⟩
        intro j hj
        exact (firstFinAux_eq_none k (Nat.le_of_succ_le hk) pred).mp hprev j hj
      · rw [ite_eq_right hp] at h
        cases h

theorem firstFin_eq_none {n : Nat} (pred : Fin n → Bool) :
    firstFin pred = none ↔ ∀ w : Fin n, pred w = false := by
  unfold firstFin
  constructor
  · intro h w
    exact (firstFinAux_eq_none n (Nat.le_refl n) pred).mp h w w.isLt
  · intro hall
    exact (firstFinAux_eq_none n (Nat.le_refl n) pred).mpr (fun j _ => hall j)

theorem firstFin_eq_some {n : Nat} (pred : Fin n → Bool) {w : Fin n}
    (h : firstFin pred = some w) :
    pred w = true ∧ ∀ j : Fin n, j.val < w.val → pred j = false := by
  have ⟨_, hpred, hmin⟩ := firstFinAux_eq_some n (Nat.le_refl n) pred w h
  exact ⟨hpred, hmin⟩

/-! ### Concrete Finite-State Bounded Snapshot Model -/

/-- Writer indices. -/
abbrev WriterId (n : Nat) := Fin n

/-- External scanner indices. -/
abbrev ExtScannerId (m : Nat) := Fin m

/-- Scan ports distinguish embedded writer scans (`Sum.inl w`) from external scans (`Sum.inr e`). -/
abbrev Port (n m : Nat) := WriterId n ⊕ ExtScannerId m

/-- Atomic publication register owned by one writer. -/
structure PubReg (n m : Nat) (Val : Type) where
  value : Val
  handshake : Port n m → Bool
  toggle : Bool
  snap : WriterId n → Val
  deriving Fintype

/-- Serialized local update phases of one writer.
The immutable update `input` is stored separately from the shared register `PubReg`. -/
inductive WriterPhase (n m : Nat) (Val : Type) where
  | idle
  | sampling (input : Val) (saved : Port n m → Option Bool)
  | scanning (input : Val) (saved : Port n m → Bool)
  deriving Fintype

/-- Per-writer handshake arming state within a single double-collect attempt. -/
inductive ArmSlot where
  | pending
  | sampled (bit : Bool)
  | armed (bit : Bool)
  deriving DecidableEq, Fintype

/-- Local state of one scanning port (embedded or external). -/
inductive ScanPhase (n m : Nat) (Val : Type) where
  | idle
  | arming (marked : WriterId n → Bool) (slots : WriterId n → ArmSlot)
  | collect1 (marked : WriterId n → Bool) (armed : WriterId n → Bool)
      (first : WriterId n → Option (PubReg n m Val))
  | collect2 (marked : WriterId n → Bool) (armed : WriterId n → Bool)
      (first : WriterId n → PubReg n m Val)
      (second : WriterId n → Option (PubReg n m Val))
  | finished (result : WriterId n → Val)

private abbrev ScanCode (n m : Nat) (Val : Type) :=
  Unit ⊕ ((WriterId n → Bool) × (WriterId n → ArmSlot)) ⊕
    ((WriterId n → Bool) × (WriterId n → Bool) × (WriterId n → Option (PubReg n m Val))) ⊕
    ((WriterId n → Bool) × (WriterId n → Bool) × (WriterId n → PubReg n m Val) ×
      (WriterId n → Option (PubReg n m Val))) ⊕ (WriterId n → Val)

private def encodeScan {n m : Nat} {Val : Type} : ScanPhase n m Val → ScanCode n m Val
  | .idle => .inl ()
  | .arming marked slots => .inr (.inl (marked, slots))
  | .collect1 marked armed first => .inr (.inr (.inl (marked, armed, first)))
  | .collect2 marked armed first second => .inr (.inr (.inr (.inl (marked, armed, first, second))))
  | .finished view => .inr (.inr (.inr (.inr view)))

instance {n m : Nat} {Val : Type} [Finite Val] : Finite (ScanPhase n m Val) := by
  let _ := Fintype.ofFinite Val
  have finiteCode : Finite (ScanCode n m Val) := inferInstance
  apply Finite.of_injective encodeScan
  intro x y same
  cases x <;> cases y <;> simp_all [encodeScan]

/-- Concrete finite-state configuration: shared publication registers, per-port probe bits,
and per-process local states. No clocks, unbounded sequence numbers, or histories exist. -/
structure State (n m : Nat) (Val : Type) where
  pub : WriterId n → PubReg n m Val
  probes : Port n m → WriterId n → Bool
  writers : WriterId n → WriterPhase n m Val
  scanners : Port n m → ScanPhase n m Val

instance {n m : Nat} {Val : Type} [Finite Val] : Finite (State n m Val) := by
  let _ := Fintype.ofFinite Val
  let _ := Fintype.ofFinite (ScanPhase n m Val)
  let encode (s : State n m Val) := (s.pub, s.probes, s.writers, s.scanners)
  apply Finite.of_injective encode
  intro x y same
  cases x
  cases y
  simp_all [encode]

/-- Initial configuration parameterized by an immutable initial value vector. -/
def State.init {n m : Nat} {Val : Type} (initVal : WriterId n → Val) : State n m Val where
  pub := fun w =>
    { value := initVal w
      handshake := fun _ => false
      toggle := false
      snap := initVal }
  probes := fun _ _ => false
  writers := fun _ => .idle
  scanners := fun _ => .idle

/-- Movement indicator for one writer in one double-collect attempt of port `p`. -/
def writerMoved {n m : Nat} {Val : Type}
    (p : Port n m) (armedBit : Bool) (r1 r2 : PubReg n m Val) : Bool :=
  (r1.handshake p != armedBit) || (r2.handshake p != armedBit) || (r1.toggle != r2.toggle)

theorem writerMoved_eq_true_iff {n m : Nat} {Val : Type}
    (p : Port n m) (armedBit : Bool) (r1 r2 : PubReg n m Val) :
    writerMoved p armedBit r1 r2 = true ↔
      r1.handshake p ≠ armedBit ∨ r2.handshake p ≠ armedBit ∨ r1.toggle ≠ r2.toggle := by
  unfold writerMoved
  generalize r1.handshake p = h1
  generalize r2.handshake p = h2
  generalize r1.toggle = t1
  generalize r2.toggle = t2
  cases h1 <;> cases h2 <;> cases armedBit <;> cases t1 <;> cases t2 <;> decide

theorem writerMoved_eq_false_iff {n m : Nat} {Val : Type}
    (p : Port n m) (armedBit : Bool) (r1 r2 : PubReg n m Val) :
    writerMoved p armedBit r1 r2 = false ↔
      r1.handshake p = armedBit ∧ r2.handshake p = armedBit ∧ r1.toggle = r2.toggle := by
  unfold writerMoved
  generalize r1.handshake p = h1
  generalize r2.handshake p = h2
  generalize r1.toggle = t1
  generalize r2.toggle = t2
  cases h1 <;> cases h2 <;> cases armedBit <;> cases t1 <;> cases t2 <;> decide

/-- Outcome of evaluating a completed double-collect attempt. -/
inductive AttemptDecision (n : Nat) (Val : Type) where
  | clean (snap : WriterId n → Val)
  | borrow (donor : WriterId n) (snap : WriterId n → Val)
  | retry (marked' : WriterId n → Bool)

/-- Deterministic attempt evaluation: clean return, first-marked-moved donor borrow,
or mark-and-restart. -/
def decideAttempt {n m : Nat} {Val : Type}
    (p : Port n m) (marked armed : WriterId n → Bool)
    (first second : WriterId n → PubReg n m Val) : AttemptDecision n Val :=
  let moved : WriterId n → Bool := fun w => writerMoved p (armed w) (first w) (second w)
  match firstFin moved with
  | none => .clean (fun w => (second w).value)
  | some _ =>
    match firstFin (fun w => moved w && marked w) with
    | some donor => .borrow donor (second donor).snap
    | none => .retry (fun w => marked w || moved w)

theorem decideAttempt_clean {n m : Nat} {Val : Type}
    {p : Port n m} {marked armed : WriterId n → Bool}
    {first second : WriterId n → PubReg n m Val} {snap : WriterId n → Val}
    (h : decideAttempt p marked armed first second = .clean snap) :
    (∀ w, writerMoved p (armed w) (first w) (second w) = false) ∧
    snap = (fun w => (second w).value) := by
  unfold decideAttempt at h
  dsimp only at h
  cases hm : firstFin (fun w => writerMoved p (armed w) (first w) (second w)) with
  | none =>
    rw [hm] at h
    dsimp only at h
    have hsnap : snap = (fun w => (second w).value) := by cases h; rfl
    exact ⟨(firstFin_eq_none _).mp hm, hsnap⟩
  | some _ =>
    rw [hm] at h
    dsimp only at h
    cases hb : firstFin (fun w => writerMoved p (armed w) (first w) (second w) && marked w) with
    | some _ =>
      rw [hb] at h
      dsimp only at h
      cases h
    | none =>
      rw [hb] at h
      dsimp only at h
      cases h

theorem decideAttempt_borrow {n m : Nat} {Val : Type}
    {p : Port n m} {marked armed : WriterId n → Bool}
    {first second : WriterId n → PubReg n m Val}
    {donor : WriterId n} {snap : WriterId n → Val}
    (h : decideAttempt p marked armed first second = .borrow donor snap) :
    writerMoved p (armed donor) (first donor) (second donor) = true ∧
    marked donor = true ∧
    (∀ j : WriterId n, j.val < donor.val →
      writerMoved p (armed j) (first j) (second j) = true → marked j = false) ∧
    snap = (second donor).snap := by
  unfold decideAttempt at h
  dsimp only at h
  cases hm : firstFin (fun w => writerMoved p (armed w) (first w) (second w)) with
  | none =>
    rw [hm] at h
    dsimp only at h
    cases h
  | some _ =>
    rw [hm] at h
    dsimp only at h
    cases hb : firstFin (fun w => writerMoved p (armed w) (first w) (second w) && marked w) with
    | none =>
      rw [hb] at h
      dsimp only at h
      cases h
    | some d =>
      rw [hb] at h
      dsimp only at h
      have hd : d = donor := by cases h; rfl
      have hsnap : snap = (second d).snap := by cases h; rfl
      subst d
      have ⟨hboth, hmin⟩ := firstFin_eq_some _ hb
      have hdm : writerMoved p (armed donor) (first donor) (second donor) = true ∧
          marked donor = true := by
        cases h1 : writerMoved p (armed donor) (first donor) (second donor) with
        | false =>
          rw [h1] at hboth
          cases hboth
        | true =>
          cases h2 : marked donor with
          | false =>
            rw [h1, h2] at hboth
            cases hboth
          | true => exact ⟨rfl, rfl⟩
      refine ⟨hdm.1, hdm.2, ?_, hsnap⟩
      intro j hj hjm
      have hjf := hmin j hj
      rw [hjm] at hjf
      cases hmk : marked j with
      | false => rfl
      | true =>
        rw [hmk] at hjf
        cases hjf

theorem decideAttempt_retry {n m : Nat} {Val : Type}
    {p : Port n m} {marked armed : WriterId n → Bool}
    {first second : WriterId n → PubReg n m Val} {marked' : WriterId n → Bool}
    (h : decideAttempt p marked armed first second = .retry marked') :
    marked' = (fun w => marked w || writerMoved p (armed w) (first w) (second w)) ∧
    (∀ w, marked w = true → marked' w = true) ∧
    (∃ w, marked w = false ∧ marked' w = true) := by
  unfold decideAttempt at h
  dsimp only at h
  cases hm : firstFin (fun w => writerMoved p (armed w) (first w) (second w)) with
  | none =>
    rw [hm] at h
    dsimp only at h
    cases h
  | some w0 =>
    rw [hm] at h
    dsimp only at h
    cases hb : firstFin (fun w => writerMoved p (armed w) (first w) (second w) && marked w) with
    | some _ =>
      rw [hb] at h
      dsimp only at h
      cases h
    | none =>
      rw [hb] at h
      dsimp only at h
      have hEq : marked' = (fun w => marked w || writerMoved p (armed w) (first w) (second w)) := by
        cases h; rfl
      have hw0 : writerMoved p (armed w0) (first w0) (second w0) = true :=
        (firstFin_eq_some _ hm).1
      have hnone : ∀ w, (writerMoved p (armed w) (first w) (second w) && marked w) = false :=
        (firstFin_eq_none _).mp hb
      have hcomb := hnone w0
      rw [hw0] at hcomb
      have hunmarked : marked w0 = false := by
        cases hmw : marked w0 with
        | false => rfl
        | true =>
          rw [hmw] at hcomb
          cases hcomb
      refine ⟨hEq, ?_, ⟨w0, hunmarked, ?_⟩⟩
      · intro w hmw
        simp [hEq, hmw]
      · simp [hEq, hunmarked, hw0]

/-- Separate action labels for every elementary shared read/write and local phase transition. -/
inductive Action (n m : Nat) (Val : Type) where
  | startUpdate (w : WriterId n) (input : Val)
  | sampleProbe (w : WriterId n) (p : Port n m)
  | startEmbeddedScan (w : WriterId n)
  | publish (w : WriterId n)
  | startExternalScan (e : ExtScannerId m)
  | completeExternalScan (e : ExtScannerId m)
  | scanArmRead (p : Port n m) (w : WriterId n)
  | scanArmWrite (p : Port n m) (w : WriterId n)
  | scanBeginCollect1 (p : Port n m)
  | scanCollect1 (p : Port n m) (w : WriterId n)
  | scanBeginCollect2 (p : Port n m)
  | scanCollect2 (p : Port n m) (w : WriterId n)
  | scanDecideClean (p : Port n m)
  | scanDecideBorrow (p : Port n m) (donor : WriterId n)
  | scanDecideRetry (p : Port n m)

/-- Elementary atomic transition relation of the bounded single-writer snapshot protocol. -/
inductive Step {n m : Nat} {Val : Type} :
    State n m Val → Action n m Val → State n m Val → Prop where
  | startUpdate {s : State n m Val} (w : WriterId n) (input : Val)
      (hWriter : s.writers w = .idle)
      (hScanner : s.scanners (.inl w) = .idle) :
      Step s (.startUpdate w input)
        { s with writers := updateAt s.writers w (.sampling input (fun _ => none)) }

  | sampleProbe {s : State n m Val} (w : WriterId n) (p : Port n m)
      (input : Val) (saved : Port n m → Option Bool)
      (hWriter : s.writers w = .sampling input saved)
      (hPending : saved p = none) :
      Step s (.sampleProbe w p)
        { s with
            writers := updateAt s.writers w
              (.sampling input (updateAt saved p (some (!(s.probes p w))))) }

  | startEmbeddedScan {s : State n m Val} (w : WriterId n)
      (input : Val) (saved : Port n m → Option Bool) (fullSaved : Port n m → Bool)
      (hWriter : s.writers w = .sampling input saved)
      (hAllSampled : ∀ p, saved p = some (fullSaved p))
      (hScanner : s.scanners (.inl w) = .idle) :
      Step s (.startEmbeddedScan w)
        { s with
            writers := updateAt s.writers w (.scanning input fullSaved),
            scanners := updateAt s.scanners (.inl w) (.arming (fun _ => false) (fun _ => .pending)) }

  | publish {s : State n m Val} (w : WriterId n)
      (input : Val) (fullSaved : Port n m → Bool) (embeddedSnap : WriterId n → Val)
      (hWriter : s.writers w = .scanning input fullSaved)
      (hScanner : s.scanners (.inl w) = .finished embeddedSnap) :
      Step s (.publish w)
        { s with
            pub := updateAt s.pub w
              { value := input,
                handshake := fullSaved,
                toggle := !(s.pub w).toggle,
                snap := embeddedSnap },
            writers := updateAt s.writers w .idle,
            scanners := updateAt s.scanners (.inl w) .idle }

  | startExternalScan {s : State n m Val} (e : ExtScannerId m)
      (hScanner : s.scanners (.inr e) = .idle) :
      Step s (.startExternalScan e)
        { s with
            scanners := updateAt s.scanners (.inr e) (.arming (fun _ => false) (fun _ => .pending)) }

  | completeExternalScan {s : State n m Val} (e : ExtScannerId m) (result : WriterId n → Val)
      (hScanner : s.scanners (.inr e) = .finished result) :
      Step s (.completeExternalScan e)
        { s with scanners := updateAt s.scanners (.inr e) .idle }

  | scanArmRead {s : State n m Val} (p : Port n m) (w : WriterId n)
      (marked : WriterId n → Bool) (slots : WriterId n → ArmSlot)
      (hScanner : s.scanners p = .arming marked slots)
      (hSlot : slots w = .pending) :
      Step s (.scanArmRead p w)
        { s with
            scanners := updateAt s.scanners p
              (.arming marked (updateAt slots w (.sampled ((s.pub w).handshake p)))) }

  | scanArmWrite {s : State n m Val} (p : Port n m) (w : WriterId n)
      (marked : WriterId n → Bool) (slots : WriterId n → ArmSlot) (bit : Bool)
      (hScanner : s.scanners p = .arming marked slots)
      (hSlot : slots w = .sampled bit) :
      Step s (.scanArmWrite p w)
        { s with
            probes := updateAt s.probes p (updateAt (s.probes p) w bit),
            scanners := updateAt s.scanners p
              (.arming marked (updateAt slots w (.armed bit))) }

  | scanBeginCollect1 {s : State n m Val} (p : Port n m)
      (marked : WriterId n → Bool) (slots : WriterId n → ArmSlot) (armed : WriterId n → Bool)
      (hScanner : s.scanners p = .arming marked slots)
      (hAllArmed : ∀ w, slots w = .armed (armed w)) :
      Step s (.scanBeginCollect1 p)
        { s with
            scanners := updateAt s.scanners p (.collect1 marked armed (fun _ => none)) }

  | scanCollect1 {s : State n m Val} (p : Port n m) (w : WriterId n)
      (marked armed : WriterId n → Bool) (first : WriterId n → Option (PubReg n m Val))
      (hScanner : s.scanners p = .collect1 marked armed first)
      (hPending : first w = none) :
      Step s (.scanCollect1 p w)
        { s with
            scanners := updateAt s.scanners p
              (.collect1 marked armed (updateAt first w (some (s.pub w)))) }

  | scanBeginCollect2 {s : State n m Val} (p : Port n m)
      (marked armed : WriterId n → Bool)
      (first : WriterId n → Option (PubReg n m Val))
      (firstFull : WriterId n → PubReg n m Val)
      (hScanner : s.scanners p = .collect1 marked armed first)
      (hAllFirst : ∀ w, first w = some (firstFull w)) :
      Step s (.scanBeginCollect2 p)
        { s with
            scanners := updateAt s.scanners p
              (.collect2 marked armed firstFull (fun _ => none)) }

  | scanCollect2 {s : State n m Val} (p : Port n m) (w : WriterId n)
      (marked armed : WriterId n → Bool)
      (first : WriterId n → PubReg n m Val)
      (second : WriterId n → Option (PubReg n m Val))
      (hScanner : s.scanners p = .collect2 marked armed first second)
      (hPending : second w = none) :
      Step s (.scanCollect2 p w)
        { s with
            scanners := updateAt s.scanners p
              (.collect2 marked armed first (updateAt second w (some (s.pub w)))) }

  | scanDecideClean {s : State n m Val} (p : Port n m)
      (marked armed : WriterId n → Bool)
      (first : WriterId n → PubReg n m Val)
      (second : WriterId n → Option (PubReg n m Val))
      (secondFull : WriterId n → PubReg n m Val)
      (snap : WriterId n → Val)
      (hScanner : s.scanners p = .collect2 marked armed first second)
      (hAllSecond : ∀ w, second w = some (secondFull w))
      (hDecide : decideAttempt p marked armed first secondFull = .clean snap) :
      Step s (.scanDecideClean p)
        { s with scanners := updateAt s.scanners p (.finished snap) }

  | scanDecideBorrow {s : State n m Val} (p : Port n m) (donor : WriterId n)
      (marked armed : WriterId n → Bool)
      (first : WriterId n → PubReg n m Val)
      (second : WriterId n → Option (PubReg n m Val))
      (secondFull : WriterId n → PubReg n m Val)
      (snap : WriterId n → Val)
      (hScanner : s.scanners p = .collect2 marked armed first second)
      (hAllSecond : ∀ w, second w = some (secondFull w))
      (hDecide : decideAttempt p marked armed first secondFull = .borrow donor snap) :
      Step s (.scanDecideBorrow p donor)
        { s with scanners := updateAt s.scanners p (.finished snap) }

  | scanDecideRetry {s : State n m Val} (p : Port n m)
      (marked armed : WriterId n → Bool)
      (first : WriterId n → PubReg n m Val)
      (second : WriterId n → Option (PubReg n m Val))
      (secondFull : WriterId n → PubReg n m Val)
      (marked' : WriterId n → Bool)
      (hScanner : s.scanners p = .collect2 marked armed first second)
      (hAllSecond : ∀ w, second w = some (secondFull w))
      (hDecide : decideAttempt p marked armed first secondFull = .retry marked') :
      Step s (.scanDecideRetry p)
        { s with
            scanners := updateAt s.scanners p (.arming marked' (fun _ => .pending)) }

/-- A nonterminal failed attempt strictly marks at least one previously unmarked writer. -/
theorem Step.scanDecideRetry_marks_new {n m : Nat} {Val : Type}
    {s s' : State n m Val} {p : Port n m}
    {marked armed : WriterId n → Bool}
    {first : WriterId n → PubReg n m Val}
    {second : WriterId n → Option (PubReg n m Val)}
    (h : Step s (.scanDecideRetry p) s')
    (hScan : s.scanners p = .collect2 marked armed first second) :
    ∃ marked',
      s'.scanners p = .arming marked' (fun _ => .pending) ∧
      (∀ w, marked w = true → marked' w = true) ∧
      (∃ w, marked w = false ∧ marked' w = true) := by
  generalize ha : Action.scanDecideRetry p = a at h
  cases h with
  | scanDecideRetry p' marked0 armed0 first0 second0 secondFull0 marked' hScan' _ hDecide =>
    have hp : p = p' := by cases ha; rfl
    subst hp
    rw [hScan] at hScan'
    have hEqM : marked0 = marked := by cases hScan'; rfl
    subst hEqM
    have ⟨_, hMono, hNew⟩ := decideAttempt_retry hDecide
    exact ⟨marked', by simp, hMono, hNew⟩
  | _ => cases ha

/-! ### Result 3: Single-Step Frame Lemmas (Probes and Publication Words) -/

/-- No step other than reader `p`'s arm write for writer `w` changes `probes p w`. -/
theorem Step.probes_eq_of_ne_armWrite {n m : Nat} {Val : Type}
    {s s' : State n m Val} {a : Action n m Val} {p : Port n m} {w : WriterId n}
    (h : Step s a s') (hne : a ≠ .scanArmWrite p w) :
    s'.probes p w = s.probes p w := by
  cases h with
  | scanArmWrite p' w' _ _ _ _ _ =>
    by_cases hp : p = p'
    · subst hp
      have hw : w ≠ w' := by
        intro heq
        subst heq
        exact hne rfl
      simp [hw]
    · simp [hp]
  | _ => rfl

/-- Neither embedded nor external scans may modify another port's probe array. -/
theorem Step.probes_port_eq_of_ne_port {n m : Nat} {Val : Type}
    {s s' : State n m Val} {a : Action n m Val} {p : Port n m}
    (h : Step s a s') (hne : ∀ w, a ≠ .scanArmWrite p w) :
    s'.probes p = s.probes p := by
  funext w
  exact h.probes_eq_of_ne_armWrite (hne w)

/-- No step other than writer `w`'s atomic publication changes its entire publication word. -/
theorem Step.pub_eq_of_ne_publish {n m : Nat} {Val : Type}
    {s s' : State n m Val} {a : Action n m Val} {w : WriterId n}
    (h : Step s a s') (hne : a ≠ .publish w) :
    s'.pub w = s.pub w := by
  cases h with
  | publish w' _ _ _ _ _ =>
    have hw : w ≠ w' := by
      intro heq
      subst heq
      exact hne rfl
    simp [hw]
  | _ => rfl

/-- An arm write writes the previously sampled bit to `probes p w`. -/
theorem Step.scanArmWrite_probe {n m : Nat} {Val : Type}
    {s s' : State n m Val} {p : Port n m} {w : WriterId n}
    {marked : WriterId n → Bool} {slots : WriterId n → ArmSlot} {bit : Bool}
    (h : Step s (.scanArmWrite p w) s')
    (hScan : s.scanners p = .arming marked slots) (hSlot : slots w = .sampled bit) :
    s'.probes p w = bit := by
  generalize ha : Action.scanArmWrite p w = a at h
  cases h with
  | scanArmWrite p' w' marked' slots' bit' hScan' hSlot' =>
    have hp : p = p' := by cases ha; rfl
    have hw : w = w' := by cases ha; rfl
    subst hp
    subst hw
    rw [hScan] at hScan'
    have hSlots : slots' = slots := by cases hScan'; rfl
    subst hSlots
    rw [hSlot] at hSlot'
    have hBit : bit' = bit := by cases hSlot'; rfl
    subst hBit
    simp
  | _ => cases ha

/-! ### Result 1: Writer/Reader-Pair Projection and Single-Step Simulation -/

/-- Pending handshake bit saved by a writer for port `p` during an active update. -/
def WriterPhase.pendingBit {n m : Nat} {Val : Type} (p : Port n m) :
    WriterPhase n m Val → Option Bool
  | .idle => none
  | .sampling _ saved => saved p
  | .scanning _ saved => some (saved p)

/-- Project the concrete global state onto the `PairWindow` for writer `w` and port `p`. -/
def pairWindow {n m : Nat} {Val : Type} (w : WriterId n) (p : Port n m)
    (s : State n m Val) : PairWindow where
  published := (s.pub w).handshake p
  toggle := (s.pub w).toggle
  nextBit := (s.writers w).pendingBit p

/-- Indicator step cost: `1` exactly for a publication by writer `w`, `0` otherwise. -/
def pubCost {n m : Nat} {Val : Type} (w : WriterId n) : Action n m Val → Nat
  | .publish w' => if w' = w then 1 else 0
  | _ => 0

theorem pubCost_eq_one_iff {n m : Nat} {Val : Type} (w : WriterId n) (a : Action n m Val) :
    pubCost w a = 1 ↔ a = .publish w := by
  cases a with
  | publish w' =>
    by_cases h : w' = w <;> simp [pubCost, h]
  | _ => simp [pubCost]

theorem pubCost_eq_zero_iff {n m : Nat} {Val : Type} (w : WriterId n) (a : Action n m Val) :
    pubCost w a = 0 ↔ a ≠ .publish w := by
  cases a with
  | publish w' =>
    by_cases h : w' = w <;> simp [pubCost, h]
  | _ => simp [pubCost]

theorem Step.pairWindow_eq_of_scanArmWrite {n m : Nat} {Val : Type}
    {s s' : State n m Val} {p' : Port n m} {w' : WriterId n}
    (h : Step s (.scanArmWrite p' w') s') (w : WriterId n) (p : Port n m) :
    pairWindow w p s' = pairWindow w p s := by
  cases h
  rfl

/-- Result 1: when reader `p`'s probe bit for writer `w` is fixed at `readerBit`,
every physical step projects to a permitted `PairWindow.Step readerBit` with cost `1`
exactly for `.publish w` and `0` for every other step. -/
theorem Step.project_pairWindow {n m : Nat} {Val : Type}
    {s s' : State n m Val} {a : Action n m Val}
    (w : WriterId n) (p : Port n m) {readerBit : Bool}
    (h : Step s a s') (hProbe : s.probes p w = readerBit) :
    PairWindow.Step readerBit (pairWindow w p s) (pubCost w a) (pairWindow w p s') := by
  cases h with
  | startUpdate w' input hWriter _ =>
    have heq :
        pairWindow w p
          { s with writers := updateAt s.writers w' (.sampling input (fun _ => none)) } =
        pairWindow w p s := by
      unfold pairWindow
      by_cases hw : w = w'
      · subst hw
        simp [WriterPhase.pendingBit, hWriter]
      · simp [hw]
    rw [heq]
    exact PairWindow.Step.idle _
  | sampleProbe w' p' input saved hWriter hPending =>
    by_cases hw : w = w'
    · subst hw
      by_cases hp : p = p'
      · subst hp
        have hNone : (pairWindow w p s).nextBit = none := by
          simp [pairWindow, hWriter, WriterPhase.pendingBit, hPending]
        have hNext :
            pairWindow w p
              { s with writers := updateAt s.writers w (.sampling input (updateAt saved p (some (!(s.probes p w))))) } =
            { pairWindow w p s with nextBit := some (!readerBit) } := by
          unfold pairWindow
          simp [WriterPhase.pendingBit, hProbe]
        rw [hNext]
        exact PairWindow.Step.sample (pairWindow w p s) hNone
      · have heq :
            pairWindow w p
              { s with writers := updateAt s.writers w (.sampling input (updateAt saved p' (some (!(s.probes p' w))))) } =
            pairWindow w p s := by
          unfold pairWindow
          simp [WriterPhase.pendingBit, hWriter, hp]
        rw [heq]
        exact PairWindow.Step.idle _
    · have heq :
          pairWindow w p
            { s with writers := updateAt s.writers w' (.sampling input (updateAt saved p' (some (!(s.probes p' w'))))) } =
          pairWindow w p s := by
        unfold pairWindow
        simp [hw]
      rw [heq]
      exact PairWindow.Step.idle _
  | startEmbeddedScan w' input saved fullSaved hWriter hAllSampled _ =>
    have heq :
        pairWindow w p
          { s with
              writers := updateAt s.writers w' (.scanning input fullSaved),
              scanners := updateAt s.scanners (.inl w')
                (.arming (fun _ => false) (fun _ => .pending)) } =
        pairWindow w p s := by
      unfold pairWindow
      by_cases hw : w = w'
      · subst hw
        simp [WriterPhase.pendingBit, hWriter, hAllSampled p]
      · simp [hw]
    rw [heq]
    exact PairWindow.Step.idle _
  | publish w' input fullSaved embeddedSnap hWriter _ =>
    by_cases hw : w = w'
    · subst hw
      have hCost : pubCost (m := m) (Val := Val) w (.publish w) = 1 := by simp [pubCost]
      rw [hCost]
      have hPending : (pairWindow w p s).nextBit = some (fullSaved p) := by
        simp [pairWindow, hWriter, WriterPhase.pendingBit]
      have hNext :
          pairWindow w p
            { s with
                pub := updateAt s.pub w
                  { value := input,
                    handshake := fullSaved,
                    toggle := !(s.pub w).toggle,
                    snap := embeddedSnap },
                writers := updateAt s.writers w .idle,
                scanners := updateAt s.scanners (.inl w) .idle } =
          ⟨fullSaved p, !(pairWindow w p s).toggle, none⟩ := by
        unfold pairWindow
        simp [WriterPhase.pendingBit]
      rw [hNext]
      exact PairWindow.Step.publish (pairWindow w p s) (fullSaved p) hPending
    · have hCost : pubCost (m := m) (Val := Val) w (.publish w') = 0 := by
        have hw' : w' ≠ w := fun h => hw h.symm
        simp [pubCost, hw']
      rw [hCost]
      have heq :
          pairWindow w p
            { s with
                pub := updateAt s.pub w'
                  { value := input,
                    handshake := fullSaved,
                    toggle := !(s.pub w').toggle,
                    snap := embeddedSnap },
                writers := updateAt s.writers w' .idle,
                scanners := updateAt s.scanners (.inl w') .idle } =
          pairWindow w p s := by
        unfold pairWindow
        simp [hw]
      rw [heq]
      exact PairWindow.Step.idle _
  | _ => exact PairWindow.Step.idle _

/-! ### Result 2 & Multi-Step Bridges: Pair Runs, Clean Pairs, and Dirty Detection -/

/-- Multi-step concrete execution (snoc-inductive to match `PairWindow.Run`).
Action traces live purely in this mathematical judgment, never in `State`. -/
inductive Exec {n m : Nat} {Val : Type} (start : State n m Val) :
    List (Action n m Val) → State n m Val → Prop where
  | nil : Exec start [] start
  | snoc {tr a mid finish} (before : Exec start tr mid) (last : Step mid a finish) :
      Exec start (tr ++ [a]) finish

/-- Multi-step execution in which reader `p`'s probe bit for writer `w` remains fixed
at `readerBit` across every state in the window. -/
inductive FixedProbeExec {n m : Nat} {Val : Type} (w : WriterId n) (p : Port n m)
    (readerBit : Bool) (start : State n m Val) :
    List (Action n m Val) → State n m Val → Prop where
  | nil (hStart : start.probes p w = readerBit) :
      FixedProbeExec w p readerBit start [] start
  | snoc {tr a mid finish}
      (before : FixedProbeExec w p readerBit start tr mid)
      (last : Step mid a finish)
      (hFinish : finish.probes p w = readerBit) :
      FixedProbeExec w p readerBit start (tr ++ [a]) finish

theorem FixedProbeExec.finish_probe {n m : Nat} {Val : Type}
    {w : WriterId n} {p : Port n m} {readerBit : Bool}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    (h : FixedProbeExec w p readerBit start tr finish) :
    finish.probes p w = readerBit := by
  cases h with
  | nil hStart => exact hStart
  | snoc _ _ hFinish => exact hFinish

theorem FixedProbeExec.toExec {n m : Nat} {Val : Type}
    {w : WriterId n} {p : Port n m} {readerBit : Bool}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    (h : FixedProbeExec w p readerBit start tr finish) :
    Exec start tr finish := by
  induction h with
  | nil _ => exact .nil
  | snoc _ last _ ih => exact .snoc ih last

/-- Exact count of publications by writer `w` in an execution trace. -/
def pubCount {n m : Nat} {Val : Type} (w : WriterId n) : List (Action n m Val) → Nat
  | [] => 0
  | a :: rest => pubCost w a + pubCount w rest

theorem pubCount_append {n m : Nat} {Val : Type} (w : WriterId n)
    (xs ys : List (Action n m Val)) :
    pubCount w (xs ++ ys) = pubCount w xs + pubCount w ys := by
  induction xs with
  | nil => simp [pubCount]
  | cons a rest ih => simp [pubCount, ih, Nat.add_assoc]

theorem pubCount_singleton {n m : Nat} {Val : Type} (w : WriterId n) (a : Action n m Val) :
    pubCount w [a] = pubCost w a := by
  simp [pubCount]

theorem pubCount_eq_zero_iff {n m : Nat} {Val : Type} (w : WriterId n)
    (tr : List (Action n m Val)) :
    pubCount w tr = 0 ↔ ∀ a ∈ tr, a ≠ .publish w := by
  induction tr with
  | nil => simp [pubCount]
  | cons a rest ih =>
    constructor
    · intro h b hb
      have h1 : pubCost w a = 0 := by
        unfold pubCount at h
        omega
      have h2 : pubCount w rest = 0 := by
        unfold pubCount at h
        omega
      have ha : a ≠ .publish w := (pubCost_eq_zero_iff w a).mp h1
      have hrest : ∀ c ∈ rest, c ≠ .publish w := ih.mp h2
      simp at hb
      cases hb with
      | inl heq => exact heq ▸ ha
      | inr hmem => exact hrest b hmem
    · intro hall
      have ha : pubCost w a = 0 := (pubCost_eq_zero_iff w a).mpr (hall a (by simp))
      have hrest : pubCount w rest = 0 := ih.mpr (fun b hb => hall b (by simp [hb]))
      simp [pubCount, ha, hrest]

theorem pubCount_pos_iff {n m : Nat} {Val : Type} (w : WriterId n)
    (tr : List (Action n m Val)) :
    0 < pubCount w tr ↔ ∃ a ∈ tr, a = .publish w := by
  constructor
  · intro hpos
    by_contra hnone
    have hall : ∀ a ∈ tr, a ≠ .publish w := by
      intro a ha heq
      exact hnone ⟨a, ha, heq⟩
    have hzero := (pubCount_eq_zero_iff w tr).mpr hall
    omega
  · intro ⟨a, ha, heq⟩
    by_contra hnot
    have hzero : pubCount w tr = 0 := by omega
    exact (pubCount_eq_zero_iff w tr).mp hzero a ha heq

/-- Multi-step Result 3 (probe preservation): without `.scanArmWrite p w`, `probes p w` is invariant. -/
theorem Exec.probes_eq_of_no_armWrite {n m : Nat} {Val : Type}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    {p : Port n m} {w : WriterId n}
    (h : Exec start tr finish) (hNoArm : ∀ a ∈ tr, a ≠ .scanArmWrite p w) :
    finish.probes p w = start.probes p w := by
  induction h with
  | nil => rfl
  | @snoc tr a mid finish before last ih =>
    have hBefore : ∀ b ∈ tr, b ≠ .scanArmWrite p w := fun b hb => hNoArm b (by simp [hb])
    have hLast : a ≠ .scanArmWrite p w := hNoArm a (by simp)
    exact (last.probes_eq_of_ne_armWrite hLast).trans (ih hBefore)

/-- Any execution without `.scanArmWrite p w` keeps `probes p w` fixed throughout the window. -/
theorem Exec.toFixedProbeExec {n m : Nat} {Val : Type}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    {w : WriterId n} {p : Port n m} {readerBit : Bool}
    (h : Exec start tr finish) (hStart : start.probes p w = readerBit)
    (hNoArm : ∀ a ∈ tr, a ≠ .scanArmWrite p w) :
    FixedProbeExec w p readerBit start tr finish := by
  induction h with
  | nil => exact .nil hStart
  | @snoc tr a mid finish before last ih =>
    have hBefore : ∀ b ∈ tr, b ≠ .scanArmWrite p w := fun b hb => hNoArm b (by simp [hb])
    have hLast : a ≠ .scanArmWrite p w := hNoArm a (by simp)
    have hFixedBefore := ih hBefore
    have hFinish : finish.probes p w = readerBit :=
      (last.probes_eq_of_ne_armWrite hLast).trans hFixedBefore.finish_probe
    exact .snoc hFixedBefore last hFinish

/-- Multi-step Result 3 (word preservation): without `.publish w`, the entire `PubReg` at `w` is invariant. -/
theorem Exec.pub_eq_of_no_publish {n m : Nat} {Val : Type}
    {start finish : State n m Val} {tr : List (Action n m Val)} {w : WriterId n}
    (h : Exec start tr finish) (hNoPub : ∀ a ∈ tr, a ≠ .publish w) :
    finish.pub w = start.pub w := by
  induction h with
  | nil => rfl
  | @snoc tr a mid finish before last ih =>
    have hBefore : ∀ b ∈ tr, b ≠ .publish w := fun b hb => hNoPub b (by simp [hb])
    have hLast : a ≠ .publish w := hNoPub a (by simp)
    exact (last.pub_eq_of_ne_publish hLast).trans (ih hBefore)

/-- Result 2 (part 1): in any fixed-probe window, the induced `PairWindow.Run` counts
the exact number of publications by writer `w` in the trace. -/
theorem FixedProbeExec.project_pairRun {n m : Nat} {Val : Type}
    {w : WriterId n} {p : Port n m} {readerBit : Bool}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    (h : FixedProbeExec w p readerBit start tr finish) :
    PairWindow.Run readerBit (pairWindow w p start) (pubCount w tr) (pairWindow w p finish) := by
  induction h with
  | nil _ => exact .empty
  | @snoc tr a mid finish before last _ ih =>
    rw [pubCount_append, pubCount_singleton]
    exact .append ih (last.project_pairWindow w p before.finish_probe)

/-- Corollary for `Exec`: any execution free of `.scanArmWrite p w` induces a `PairWindow.Run`
counting the exact number of publications by writer `w`. -/
theorem Exec.project_pairRun {n m : Nat} {Val : Type}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    (w : WriterId n) (p : Port n m)
    (h : Exec start tr finish) (hNoArm : ∀ a ∈ tr, a ≠ .scanArmWrite p w) :
    PairWindow.Run (start.probes p w) (pairWindow w p start) (pubCount w tr)
      (pairWindow w p finish) :=
  (h.toFixedProbeExec rfl hNoArm).project_pairRun

/-- Result 2 (part 2): in a fixed-probe window, a clean pair implies zero publications by
writer `w`, no `.publish w` action in the trace, and an identical `PubReg` word at `w`. -/
theorem FixedProbeExec.clean_pair_no_publication {n m : Nat} {Val : Type}
    {w : WriterId n} {p : Port n m} {readerBit : Bool}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    (h : FixedProbeExec w p readerBit start tr finish)
    (hMatched : (finish.pub w).handshake p = readerBit)
    (hToggle : (finish.pub w).toggle = (start.pub w).toggle) :
    pubCount w tr = 0 ∧ (∀ a ∈ tr, a ≠ .publish w) ∧ finish.pub w = start.pub w := by
  have hRun := h.project_pairRun
  have hZero : pubCount w tr = 0 := hRun.clean_pair_no_publication hMatched hToggle
  have hNoPub : ∀ a ∈ tr, a ≠ .publish w := (pubCount_eq_zero_iff w tr).mp hZero
  have hPubEq : finish.pub w = start.pub w := h.toExec.pub_eq_of_no_publish hNoPub
  exact ⟨hZero, hNoPub, hPubEq⟩

/-- `Exec` version of clean-pair preservation for double-collect verification. -/
theorem Exec.clean_pair_no_publication {n m : Nat} {Val : Type}
    {start finish : State n m Val} {tr : List (Action n m Val)}
    {w : WriterId n} {p : Port n m}
    (h : Exec start tr finish)
    (hNoArm : ∀ a ∈ tr, a ≠ .scanArmWrite p w)
    (hMatched : (finish.pub w).handshake p = start.probes p w)
    (hToggle : (finish.pub w).toggle = (start.pub w).toggle) :
    pubCount w tr = 0 ∧ (∀ a ∈ tr, a ≠ .publish w) ∧ finish.pub w = start.pub w :=
  (h.toFixedProbeExec rfl hNoArm).clean_pair_no_publication hMatched hToggle

/-- Concrete dirty-detection bridge reusing `PairWindow.dirty_implies_publication`:
across an arm-read-to-arm-write interleaving, the arm write itself, and both collects,
observing `writerMoved = true` implies at least one genuine `.publish w` step. -/
theorem Exec.dirty_implies_publication {n m : Nat} {Val : Type}
    {start beforeArm afterArm left right : State n m Val}
    {trBefore trAfter trBetween : List (Action n m Val)}
    {w : WriterId n} {p : Port n m}
    (hArming : Exec start trBefore beforeArm)
    (hNoArmBefore : ∀ a ∈ trBefore, a ≠ .scanArmWrite p w)
    (hArmWrite : Step beforeArm (.scanArmWrite p w) afterArm)
    (hArmedBit : afterArm.probes p w = (start.pub w).handshake p)
    (hCollecting : Exec afterArm trAfter left)
    (hNoArmAfter : ∀ a ∈ trAfter, a ≠ .scanArmWrite p w)
    (hChecking : Exec left trBetween right)
    (hNoArmBetween : ∀ a ∈ trBetween, a ≠ .scanArmWrite p w)
    (hDirty : writerMoved p ((start.pub w).handshake p) (left.pub w) (right.pub w) = true) :
    0 < pubCount w (trBefore ++ [.scanArmWrite p w] ++ trAfter ++ trBetween) ∧
    ∃ a ∈ trBefore ++ [.scanArmWrite p w] ++ trAfter ++ trBetween, a = .publish w := by
  have hRunArming :
      PairWindow.Run (start.probes p w) (pairWindow w p start) (pubCount w trBefore)
        (pairWindow w p beforeArm) :=
    hArming.project_pairRun w p hNoArmBefore
  have hWinEq : pairWindow w p afterArm = pairWindow w p beforeArm :=
    hArmWrite.pairWindow_eq_of_scanArmWrite w p
  have hRunCollecting :
      PairWindow.Run (pairWindow w p start).published (pairWindow w p beforeArm)
        (pubCount w trAfter) (pairWindow w p left) := by
    have hRaw := (hCollecting.toFixedProbeExec hArmedBit hNoArmAfter).project_pairRun
    rw [hWinEq] at hRaw
    exact hRaw
  have hLeftProbe : left.probes p w = (start.pub w).handshake p :=
    (hCollecting.probes_eq_of_no_armWrite hNoArmAfter).trans hArmedBit
  have hRunChecking :
      PairWindow.Run (pairWindow w p start).published (pairWindow w p left)
        (pubCount w trBetween) (pairWindow w p right) :=
    (hChecking.toFixedProbeExec hLeftProbe hNoArmBetween).project_pairRun
  have hDirtyProp :
      (pairWindow w p left).published ≠ (pairWindow w p start).published ∨
      (pairWindow w p right).published ≠ (pairWindow w p start).published ∨
      (pairWindow w p left).toggle ≠ (pairWindow w p right).toggle :=
    (writerMoved_eq_true_iff p ((start.pub w).handshake p) (left.pub w) (right.pub w)).mp hDirty
  have hSumPos : 0 < pubCount w trBefore + pubCount w trAfter + pubCount w trBetween :=
    PairWindow.dirty_implies_publication hRunArming hRunCollecting hRunChecking hDirtyProp
  have hTotalPos :
      0 < pubCount w (trBefore ++ [.scanArmWrite p w] ++ trAfter ++ trBetween) := by
    rw [pubCount_append, pubCount_append, pubCount_append, pubCount_singleton]
    change 0 < pubCount w trBefore + 0 + pubCount w trAfter + pubCount w trBetween
    omega
  exact ⟨hTotalPos, (pubCount_pos_iff w _).mp hTotalPos⟩

/-- For fixed population sizes and a finite data domain, the concrete
protocol configuration space is finite. Execution witnesses and physical
positions are outside this configuration type. -/
theorem finite_configurations {n m : Nat} {Val : Type} [Finite Val] :
    Finite (State n m Val) := inferInstance


theorem Exec.append {n m : Nat} {Val : Type}
    {start middle finish : State n m Val} {left right : List (Action n m Val)}
    (prefixExec : Exec start left middle) (suffixExec : Exec middle right finish) :
    Exec start (left ++ right) finish := by
  induction suffixExec with
  | nil => simpa using prefixExec
  | snoc _ step ih =>
    rw [← List.append_assoc]
    exact .snoc ih step

/-- Evidence that a component's two samples straddle a common state cut.
The trace invariant connecting scan buffers to primitive reads will supply
this evidence, including the unchanged probe. -/
structure ComponentReads {n m : Nat} {Val : Type} (p : Port n m) (w : WriterId n)
    (cut : State n m Val) (armed : Bool) (first second : PubReg n m Val) where
  left : State n m Val
  right : State n m Val
  before : List (Action n m Val)
  after : List (Action n m Val)
  toCut : Exec left before cut
  fromCut : Exec cut after right
  firstIsRead : left.pub w = first
  secondIsRead : right.pub w = second
  armedProbe : left.probes p w = armed
  noNewArm : ∀ a ∈ before ++ after, a ≠ .scanArmWrite p w

theorem ComponentReads.clean_at_cut {n m : Nat} {Val : Type} {p : Port n m} {w : WriterId n}
    {cut : State n m Val} {armed : Bool} {first second : PubReg n m Val}
    (reads : ComponentReads p w cut armed first second)
    (stable : writerMoved p armed first second = false) : (cut.pub w).value = second.value := by
  have clean := (writerMoved_eq_false_iff p armed first second).mp stable
  have rightMatches : (reads.right.pub w).handshake p = reads.left.probes p w := by
    rw [reads.secondIsRead, reads.armedProbe]
    exact clean.2.1
  have toggle : (reads.right.pub w).toggle = (reads.left.pub w).toggle := by
    rw [reads.secondIsRead, reads.firstIsRead]
    exact clean.2.2.symm
  obtain ⟨_, noPublication, endpoints⟩ :=
    (reads.toCut.append reads.fromCut).clean_pair_no_publication reads.noNewArm rightMatches toggle
  have cutWord := reads.toCut.pub_eq_of_no_publish (fun a member =>
    noPublication a (List.mem_append_left _ member))
  rw [cutWord, ← endpoints, reads.secondIsRead]

/-- A successful bounded double collect returns the vector at the common
cut, provided the physical scan phase has paired every saved read. -/
theorem clean_attempt_at_common_cut {n m : Nat} {Val : Type}
    {p : Port n m} {marked armed : WriterId n → Bool}
    {first second : WriterId n → PubReg n m Val} {view : WriterId n → Val}
    (cut : State n m Val) (success : decideAttempt p marked armed first second = .clean view)
    (physical : ∀ w, Nonempty (ComponentReads p w cut (armed w) (first w) (second w))) :
    (fun w => (cut.pub w).value) = view := by
  obtain ⟨stable, values⟩ := decideAttempt_clean success
  rw [values]
  funext w
  obtain ⟨reads⟩ := physical w
  exact reads.clean_at_cut (stable w)


/-- The scan port affected by an action, including embedded scan boundaries. -/
def Action.scanOwner {n m : Nat} {Val : Type} : Action n m Val → Option (Port n m)
  | .startEmbeddedScan w | .publish w => some (.inl w)
  | .startExternalScan e | .completeExternalScan e => some (.inr e)
  | .scanArmRead p _ | .scanArmWrite p _ | .scanBeginCollect1 p | .scanCollect1 p _
  | .scanBeginCollect2 p | .scanCollect2 p _ | .scanDecideClean p
  | .scanDecideBorrow p _ | .scanDecideRetry p => some p
  | .startUpdate .. | .sampleProbe .. => none

/-- A new use of a scan port, either by an external caller or by its
writer before publication. -/
inductive Action.StartsScan {n m : Nat} {Val : Type} : Action n m Val → Port n m → Prop
  | embedded (w : WriterId n) : StartsScan (.startEmbeddedScan w) (.inl w)
  | external (q : ExtScannerId m) : StartsScan (.startExternalScan q) (.inr q)

theorem Action.StartsScan.owner {n m : Nat} {Val : Type} {a : Action n m Val} {p : Port n m}
    (starts : a.StartsScan p) : a.scanOwner = some p := by
  cases starts <;> rfl

private inductive Action.ClosesScan {n m : Nat} {Val : Type} : Action n m Val → Port n m → Prop
  | embedded (w : WriterId n) : ClosesScan (.publish w) (.inl w)
  | external (q : ExtScannerId m) : ClosesScan (.completeExternalScan q) (.inr q)

/-- The part of a concrete step visible to a scan port. Samples retain the
actual record or bit of the prestate. -/
inductive ScanEdge {n m : Nat} {Val : Type} (p : Port n m) (s : State n m Val) :
    ScanPhase n m Val → Action n m Val → ScanPhase n m Val → Prop where
  | other {a} (different : a.scanOwner ≠ some p) : ScanEdge p s (s.scanners p) a (s.scanners p)
  | start {a} (localStart : a.StartsScan p) :
      ScanEdge p s .idle a (.arming (fun _ => false) (fun _ => .pending))
  | close {a view} (localClose : a.ClosesScan p) :
      ScanEdge p s (.finished view) a .idle
  | armRead {marked slots w} (pending : slots w = .pending) :
      ScanEdge p s (.arming marked slots) (.scanArmRead p w)
        (.arming marked (updateAt slots w (.sampled ((s.pub w).handshake p))))
  | armWrite {marked slots w bit} (slot : slots w = .sampled bit) :
      ScanEdge p s (.arming marked slots) (.scanArmWrite p w) (.arming marked (updateAt slots w (.armed bit)))
  | beginFirst {marked slots armed} (ready : ∀ w, slots w = .armed (armed w)) :
      ScanEdge p s (.arming marked slots) (.scanBeginCollect1 p) (.collect1 marked armed (fun _ => none))
  | readFirst {marked armed first w} (pending : first w = none) :
      ScanEdge p s (.collect1 marked armed first) (.scanCollect1 p w)
        (.collect1 marked armed (updateAt first w (some (s.pub w))))
  | beginSecond {marked armed first full} (ready : ∀ w, first w = some (full w)) :
      ScanEdge p s (.collect1 marked armed first) (.scanBeginCollect2 p) (.collect2 marked armed full (fun _ => none))
  | readSecond {marked armed first second w} (pending : second w = none) :
      ScanEdge p s (.collect2 marked armed first second) (.scanCollect2 p w)
        (.collect2 marked armed first (updateAt second w (some (s.pub w))))
  | clean {marked armed first second full view}
      (ready : ∀ w, second w = some (full w)) (decision : decideAttempt p marked armed first full = .clean view) :
      ScanEdge p s (.collect2 marked armed first second) (.scanDecideClean p) (.finished view)
  | borrow {marked armed first second full donor view}
      (ready : ∀ w, second w = some (full w)) (decision : decideAttempt p marked armed first full = .borrow donor view) :
      ScanEdge p s (.collect2 marked armed first second) (.scanDecideBorrow p donor) (.finished view)
  | retry {marked armed first second full marked'}
      (ready : ∀ w, second w = some (full w)) (decision : decideAttempt p marked armed first full = .retry marked') :
      ScanEdge p s (.collect2 marked armed first second) (.scanDecideRetry p)
        (.arming marked' (fun _ => .pending))

theorem Step.at_scan_port {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    (step : Step s a t) (p : Port n m) : ScanEdge p s (s.scanners p) a (t.scanners p) := by
  have keep {a} {owner : Port n m} {phase : ScanPhase n m Val}
      (label : a.scanOwner = some owner) (other : p ≠ owner) :
      ScanEdge p s (s.scanners p) a (updateAt s.scanners owner phase p) := by
    rw [updateAt_ne _ _ _ _ other]
    exact .other (by simpa [label] using Ne.symm other)
  cases step with
  | startUpdate w value idle scanIdle => exact .other (by simp [Action.scanOwner])
  | sampleProbe w port value saved phase pending => exact .other (by simp [Action.scanOwner])
  | startEmbeddedScan w value saved echo writer complete phase =>
    by_cases same : p = .inl w
    · subst p
      simpa [phase] using (ScanEdge.start (s := s) (a := .startEmbeddedScan w) (.embedded w))
    · exact keep rfl same
  | publish w value echo view writer phase =>
    by_cases same : p = .inl w
    · subst p
      simpa [phase] using (ScanEdge.close (s := s) (a := .publish w) (.embedded w))
    · exact keep rfl same
  | startExternalScan q phase =>
    by_cases same : p = .inr q
    · subst p
      simpa [phase] using (ScanEdge.start (s := s) (a := .startExternalScan q) (.external q))
    · exact keep rfl same
  | completeExternalScan q view phase =>
    by_cases same : p = .inr q
    · subst p
      simpa [phase] using (ScanEdge.close (s := s) (a := .completeExternalScan q) (.external q))
    · exact keep rfl same
  | scanArmRead q w marked slots phase pending =>
    by_cases same : p = q
    · subst p
      simpa [phase] using (ScanEdge.armRead (p := q) (s := s) (marked := marked) (slots := slots) (w := w) pending)
    · exact keep rfl same
  | scanArmWrite q w marked slots bit phase slot =>
    by_cases same : p = q
    · subst p
      simpa [phase] using (ScanEdge.armWrite (p := q) (s := s) (marked := marked) slot)
    · exact keep rfl same
  | scanBeginCollect1 q marked slots armed phase ready =>
    by_cases same : p = q
    · subst p
      simpa [phase] using (ScanEdge.beginFirst (p := q) (s := s) (marked := marked) ready)
    · exact keep rfl same
  | scanCollect1 q w marked armed first phase pending =>
    by_cases same : p = q
    · subst p
      simpa [phase] using
        (ScanEdge.readFirst (p := q) (s := s) (marked := marked) (armed := armed) (first := first) (w := w) pending)
    · exact keep rfl same
  | scanBeginCollect2 q marked armed first full phase ready =>
    by_cases same : p = q
    · subst p
      simpa [phase] using (ScanEdge.beginSecond (p := q) (s := s) (marked := marked) (armed := armed) ready)
    · exact keep rfl same
  | scanCollect2 q w marked armed first second phase pending =>
    by_cases same : p = q
    · subst p
      simpa [phase] using (ScanEdge.readSecond (p := q) (s := s) (marked := marked)
        (armed := armed) (first := first) (second := second) (w := w) pending)
    · exact keep rfl same
  | scanDecideClean q marked armed first second full view phase ready decision =>
    by_cases same : p = q
    · subst p
      simpa [phase] using ScanEdge.clean (s := s) ready decision
    · exact keep rfl same
  | scanDecideBorrow q donor marked armed first second full view phase ready decision =>
    by_cases same : p = q
    · subst p
      simpa [phase] using ScanEdge.borrow (s := s) ready decision
    · exact keep rfl same
  | scanDecideRetry q marked armed first second full marked' phase ready decision =>
    by_cases same : p = q
    · subst p
      simpa [phase] using ScanEdge.retry (s := s) ready decision
    · exact keep rfl same


/-- A finite physical schedule with total indexing; only indices below
`length` are execution steps. -/
structure Trace (n m : Nat) (Val : Type) where
  length : Nat
  state : Nat → State n m Val
  action : Nat → Action n m Val
  valid : ∀ i, i < length → Step (state i) (action i) (state (i + 1))

private structure ArmedThrough {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (armed : WriterId n → Bool) (start finish : Nat) : Prop where
  probe : ∀ w, (tr.state finish).probes p w = armed w
  noWrites : ∀ i, start ≤ i → i < finish → ∀ w, tr.action i ≠ .scanArmWrite p w
  noStarts : ∀ i, start ≤ i → i < finish → ¬ (tr.action i).StartsScan p

private theorem ArmedThrough.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {armed : WriterId n → Bool} {b t : Nat} {a : Action n m Val}
    (known : ArmedThrough tr p armed b t)
    (step : Step (tr.state t) a (tr.state (t + 1))) (label : tr.action t = a)
    (unchanged : ∀ w, a ≠ .scanArmWrite p w) (noStart : ¬ a.StartsScan p) :
    ArmedThrough tr p armed b (t + 1) := by
  refine ⟨fun w => (step.probes_eq_of_ne_armWrite (unchanged w)).trans (known.probe w), ?_, ?_⟩
  · intro i lower upper w
    by_cases before : i < t
    · exact known.noWrites i lower before w
    have same : i = t := by omega
    subst i
    rw [label]
    exact unchanged w
  · intro i lower upper h
    by_cases before : i < t
    · exact known.noStarts i lower before h
    have same : i = t := by omega
    subst i
    exact noStart (label ▸ h)

private def CollectInv {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (t : Nat) : ScanPhase n m Val → Prop
  | .idle | .finished _ => True
  | .arming _ slots => ∀ w bit, slots w = .armed bit → (tr.state t).probes p w = bit
  | .collect1 _ armed first =>
    ∃ b ≤ t, ArmedThrough tr p armed b t ∧
      ∀ w word, first w = some word → ∃ i, b ≤ i ∧ i < t ∧
        tr.action i = .scanCollect1 p w ∧ (tr.state i).pub w = word
  | .collect2 _ armed first second =>
    ∃ b c, b ≤ c ∧ c ≤ t ∧ ArmedThrough tr p armed b t ∧
      (∀ w, ∃ i, b ≤ i ∧ i < c ∧ tr.action i = .scanCollect1 p w ∧ (tr.state i).pub w = first w) ∧
      (∀ w word, second w = some word → ∃ i, c ≤ i ∧ i < t ∧
        tr.action i = .scanCollect2 p w ∧ (tr.state i).pub w = word)

private theorem collect_inv_stable_advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {t : Nat} {a : Action n m Val} {phase : ScanPhase n m Val}
    (step : Step (tr.state t) a (tr.state (t + 1))) (label : tr.action t = a)
    (unchanged : ∀ w, a ≠ .scanArmWrite p w) (noStart : ¬ a.StartsScan p)
    (old : CollectInv tr p t phase) :
    CollectInv tr p (t + 1) phase := by
  cases phase with
  | idle | finished => trivial
  | arming =>
    intro w bit slot
    exact (step.probes_eq_of_ne_armWrite (unchanged w)).trans (old w bit slot)
  | collect1 =>
    obtain ⟨b, started, armed, earlier⟩ := old
    refine ⟨b, by omega, armed.advance step label unchanged noStart, ?_⟩
    intro w word sample
    obtain ⟨i, lo, hi, read, eq⟩ := earlier w word sample
    exact ⟨i, lo, by omega, read, eq⟩
  | collect2 =>
    obtain ⟨b, c, bBefore, cut, armed, first, second⟩ := old
    refine ⟨b, c, bBefore, by omega, armed.advance step label unchanged noStart, first, ?_⟩
    intro w word sample
    obtain ⟨i, lo, hi, read, eq⟩ := second w word sample
    exact ⟨i, lo, by omega, read, eq⟩

private theorem collect_inv_edge {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {t : Nat} {a : Action n m Val} {before after : ScanPhase n m Val}
    (step : Step (tr.state t) a (tr.state (t + 1))) (label : tr.action t = a)
    (source : (tr.state t).scanners p = before)
    (edge : ScanEdge p (tr.state t) before a after) (old : CollectInv tr p t before) :
    CollectInv tr p (t + 1) after := by
  cases edge with
  | other different =>
    apply collect_inv_stable_advance step label _ _ old
    · intro w equal
      exact different (by rw [equal]; rfl)
    · exact fun starts => different starts.owner
  | start _ | retry _ _ =>
    intro w bit slot
    cases slot
  | close _ | clean _ _ | borrow _ _ =>
    trivial
  | @armRead marked slots writer pending =>
    intro w bit slot
    by_cases same : w = writer
    · subst w
      simp at slot
    · rw [updateAt_ne _ _ _ _ same] at slot
      exact (step.probes_eq_of_ne_armWrite (by intro h; cases h)).trans (old w bit slot)
  | @armWrite marked slots writer value sampled =>
    intro w bit slot
    by_cases same : w = writer
    · subst w
      simp only [updateAt_self, ArmSlot.armed.injEq] at slot
      subst bit
      exact step.scanArmWrite_probe source sampled
    · rw [updateAt_ne _ _ _ _ same] at slot
      exact (step.probes_eq_of_ne_armWrite (fun equal =>
        same (Action.scanArmWrite.inj equal).2.symm)).trans (old w bit slot)
  | @beginFirst marked slots armed ready =>
    refine ⟨t + 1, Nat.le_refl _, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro w
      exact (step.probes_eq_of_ne_armWrite (by intro h; cases h)).trans (old w (armed w) (ready w))
    · intro i lo hi
      omega
    · intro i lo hi
      omega
    · intro w word sample
      cases sample
  | @readFirst marked armed first writer pending =>
    obtain ⟨b, started, through, reads⟩ := old
    refine ⟨b, by omega, through.advance step label (by intro w h; cases h) (by intro h; cases h), ?_⟩
    intro w word sample
    by_cases same : w = writer
    · subst w
      simp only [updateAt_self, Option.some.injEq] at sample
      exact ⟨t, started, Nat.lt_succ_self _, label, sample⟩
    · rw [updateAt_ne _ _ _ _ same] at sample
      obtain ⟨i, lo, hi, actual, eq⟩ := reads w word sample
      exact ⟨i, lo, by omega, actual, eq⟩
  | @beginSecond marked armed first full ready =>
    obtain ⟨b, started, through, reads⟩ := old
    refine ⟨b, t + 1, by omega, Nat.le_refl _, through.advance step label (by intro w h; cases h) (by intro h; cases h), ?_, ?_⟩
    · intro w
      obtain ⟨i, lo, hi, actual, eq⟩ := reads w (full w) (ready w)
      exact ⟨i, lo, by omega, actual, eq⟩
    · intro w word sample
      cases sample
  | @readSecond marked armed first second writer pending =>
    obtain ⟨b, c, bBefore, cut, through, firstReads, secondReads⟩ := old
    refine ⟨b, c, bBefore, by omega, through.advance step label (by intro w h; cases h) (by intro h; cases h), firstReads, ?_⟩
    intro w word sample
    by_cases same : w = writer
    · subst w
      simp only [updateAt_self, Option.some.injEq] at sample
      exact ⟨t, cut, Nat.lt_succ_self _, label, sample⟩
    · rw [updateAt_ne _ _ _ _ same] at sample
      obtain ⟨i, lo, hi, actual, eq⟩ := secondReads w word sample
      exact ⟨i, lo, by omega, actual, eq⟩

private theorem Trace.collect_provenance {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (inactive : (tr.state 0).scanners p = .idle) :
    ∀ t ≤ tr.length, CollectInv tr p t ((tr.state t).scanners p) := by
  intro t
  induction t with
  | zero => intro _; rw [inactive]; trivial
  | succ t ih =>
    intro bound
    have step := tr.valid t (by omega)
    exact collect_inv_edge step rfl rfl (step.at_scan_port p) (ih (by omega))


/-- Actions from an explicitly bounded physical segment, preserving order. -/
def Trace.window {n m : Nat} {Val : Type} (tr : Trace n m Val) (start : Nat) : Nat → List (Action n m Val)
  | 0 => []
  | d + 1 => tr.window start d ++ [tr.action (start + d)]

private theorem Trace.window_member {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (start len : Nat) {a : Action n m Val} (member : a ∈ tr.window start len) :
    ∃ i, start ≤ i ∧ i < start + len ∧ tr.action i = a := by
  induction len with
  | zero => cases member
  | succ d ih =>
    change a ∈ tr.window start d ++ [tr.action (start + d)] at member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨i, lo, hi, eq⟩ := ih left
      exact ⟨i, lo, by omega, eq⟩
    · have eq := List.mem_singleton.mp right
      exact ⟨start + d, by omega, by omega, eq.symm⟩

theorem Trace.exec_window {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (start len : Nat) (bound : start + len ≤ tr.length) :
    Exec (tr.state start) (tr.window start len) (tr.state (start + len)) := by
  induction len with
  | zero => exact .nil
  | succ d ih =>
    change Exec (tr.state start) (tr.window start d ++ [tr.action (start + d)])
      (tr.state (start + d + 1))
    exact .snoc (ih (by omega)) (tr.valid (start + d) (by omega))

private theorem Trace.exec_between {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {start finish : Nat} (ordered : start ≤ finish) (bound : finish ≤ tr.length) :
    Exec (tr.state start) (tr.window start (finish - start)) (tr.state finish) := by
  have eq : start + (finish - start) = finish := by omega
  have run := tr.exec_window start (finish - start) (by rwa [eq])
  rwa [eq] at run

private theorem ArmedThrough.probe_at {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {armed : WriterId n → Bool} {b t : Nat}
    (proof : ArmedThrough tr p armed b t) (within : t ≤ tr.length)
    (i : Nat) (after : b ≤ i) (before : i ≤ t) (w : WriterId n) :
    (tr.state i).probes p w = armed w := by
  have run := tr.exec_between before within
  have same := run.probes_eq_of_no_armWrite (p := p) (w := w) (fun a member => by
    obtain ⟨j, lo, hi, label⟩ := tr.window_member i (t - i) member
    exact label ▸ proof.noWrites j (by omega) (by omega) w)
  exact same.symm.trans (proof.probe w)

/-- The samples stored in the second collect give concrete read windows
straddling one common point, with no rearming between the reads. -/
private theorem Trace.component_reads {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {t : Nat} (bound : t ≤ tr.length) {marked armed : WriterId n → Bool}
    {first full : WriterId n → PubReg n m Val} {second : WriterId n → Option (PubReg n m Val)}
    (known : CollectInv tr p t (.collect2 marked armed first second))
    (ready : ∀ w, second w = some (full w)) :
    ∃ b c, b ≤ c ∧ c ≤ t ∧ ArmedThrough tr p armed b t ∧
      ∀ w, Nonempty (ComponentReads p w (tr.state c) (armed w) (first w) (full w)) := by
  obtain ⟨b, c, beforeCut, cut, through, firstReads, secondReads⟩ := known
  refine ⟨b, c, beforeCut, cut, through, ?_⟩
  intro w
  obtain ⟨i, ilo, ihi, _, sampledFirst⟩ := firstReads w
  obtain ⟨j, jlo, jhi, _, sampledSecond⟩ := secondReads w (full w) (ready w)
  refine ⟨⟨tr.state i, tr.state j, tr.window i (c - i), tr.window c (j - c),
    tr.exec_between (by omega) (by omega), tr.exec_between jlo (by omega),
    sampledFirst, sampledSecond, through.probe_at bound i ilo (by omega) w, ?_⟩⟩
  intro a member
  rcases List.mem_append.mp member with left | right
  · obtain ⟨pos, lo, hi, label⟩ := tr.window_member i (c - i) left
    exact label ▸ through.noWrites pos (by omega) (by omega) w
  · obtain ⟨pos, lo, hi, label⟩ := tr.window_member c (j - c) right
    exact label ▸ through.noWrites pos (by omega) (by omega) w

private theorem Step.clean_result {n m : Nat} {Val : Type} {s t : State n m Val} {p : Port n m}
    (step : Step s (.scanDecideClean p) t) :
    ∃ marked armed first second full view,
      s.scanners p = .collect2 marked armed first second ∧
      (∀ w, second w = some (full w)) ∧ decideAttempt p marked armed first full = .clean view ∧
      t.scanners p = .finished view := by
  cases step with
  | scanDecideClean _ _ _ _ _ _ _ phase ready result =>
    exact ⟨_, _, _, _, _, _, phase, ready, result, by simp⟩

/-- A concrete clean decision in a scan that starts idle returns the
snapshot of the shared words at an actual earlier state boundary. -/
theorem Trace.clean_decision_at_cut {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (inactive : (tr.state 0).scanners p = .idle) {t : Nat}
    (within : t < tr.length) (decision : tr.action t = .scanDecideClean p) :
    ∃ c ≤ t, (∀ start, start < t → (tr.action start).StartsScan p → start < c) ∧
      (tr.state (t + 1)).scanners p = .finished (fun w => ((tr.state c).pub w).value) := by
  have provenance := tr.collect_provenance p inactive t (Nat.le_of_lt within)
  have step := tr.valid t within
  rw [decision] at step
  obtain ⟨_, _, _, _, _, _, phase, ready, result, finished⟩ := step.clean_result
  rw [phase] at provenance
  obtain ⟨b, c, bBefore, cut, through, physical⟩ := tr.component_reads (Nat.le_of_lt within) provenance ready
  refine ⟨c, cut, ?_, finished.trans
    (congrArg ScanPhase.finished (clean_attempt_at_common_cut (tr.state c) result physical).symm)⟩
  intro start before entered
  by_contra! tooLate
  exact through.noStarts start (by omega) before entered

private def ProbeRead {n m : Nat} {Val : Type} (tr : Trace n m Val) (p : Port n m)
    (w : WriterId n) (bit : Bool) (b t : Nat) : Prop :=
  ∃ read, b ≤ read ∧ read < t ∧ tr.action read = .scanArmRead p w ∧ ((tr.state read).pub w).handshake p = bit ∧
    ∀ i, read < i → i < t → tr.action i ≠ .scanArmWrite p w

private def ProbeArmed {n m : Nat} {Val : Type} (tr : Trace n m Val) (p : Port n m)
    (w : WriterId n) (bit : Bool) (b t : Nat) : Prop :=
  ∃ write < t, ProbeRead tr p w bit b write ∧ tr.action write = .scanArmWrite p w ∧
    (tr.state (write + 1)).probes p w = bit ∧
    ∀ i, write < i → i < t → tr.action i ≠ .scanArmWrite p w

private theorem no_arm_extend {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {w : WriterId n} {start t : Nat}
    (old : ∀ i, start < i → i < t → tr.action i ≠ .scanArmWrite p w)
    (next : tr.action t ≠ .scanArmWrite p w) :
    ∀ i, start < i → i < t + 1 → tr.action i ≠ .scanArmWrite p w := by
  intro i lo hi
  by_cases before : i < t
  · exact old i lo before
  have equal : i = t := by omega
  subst i
  exact next

private theorem ProbeRead.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {w : WriterId n} {bit : Bool} {b t : Nat}
    (known : ProbeRead tr p w bit b t) (next : tr.action t ≠ .scanArmWrite p w) :
    ProbeRead tr p w bit b (t + 1) := by
  obtain ⟨i, lo, lt, read, sample, quiet⟩ := known
  exact ⟨i, lo, by omega, read, sample, no_arm_extend quiet next⟩

private theorem ProbeArmed.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {w : WriterId n} {bit : Bool} {b t : Nat}
    (known : ProbeArmed tr p w bit b t) (next : tr.action t ≠ .scanArmWrite p w) :
    ProbeArmed tr p w bit b (t + 1) := by
  obtain ⟨i, lt, sampled, wrote, bitValue, quiet⟩ := known
  exact ⟨i, by omega, sampled, wrote, bitValue, no_arm_extend quiet next⟩

private def SlotHistory {n m : Nat} {Val : Type} (tr : Trace n m Val) (p : Port n m)
    (w : WriterId n) (b t : Nat) : ArmSlot → Prop
  | .pending => True
  | .sampled bit => ProbeRead tr p w bit b t
  | .armed bit => ProbeArmed tr p w bit b t

private theorem SlotHistory.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {w : WriterId n} {b t : Nat} {slot : ArmSlot}
    (known : SlotHistory tr p w b t slot) (next : tr.action t ≠ .scanArmWrite p w) :
    SlotHistory tr p w b (t + 1) slot := by
  cases slot with
  | pending => trivial
  | sampled bit => exact ProbeRead.advance known next
  | armed bit => exact ProbeArmed.advance known next

private def ArmInv {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (b t : Nat) : ScanPhase n m Val → Prop
  | .idle | .finished _ => True
  | .arming _ slots => ∀ w, SlotHistory tr p w b t (slots w)
  | .collect1 _ armed _ | .collect2 _ armed _ _ => ∀ w, ProbeArmed tr p w (armed w) b t

private theorem arm_inv_stable_advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {b t : Nat} {phase : ScanPhase n m Val}
    (unchanged : ∀ w, tr.action t ≠ .scanArmWrite p w) (old : ArmInv tr p b t phase) :
    ArmInv tr p b (t + 1) phase := by
  cases phase with
  | idle | finished => trivial
  | arming => exact fun w => SlotHistory.advance (old w) (unchanged w)
  | collect1 | collect2 => exact fun w => ProbeArmed.advance (old w) (unchanged w)

private theorem arm_inv_edge {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {b t : Nat} {a : Action n m Val} {before after : ScanPhase n m Val}
    (step : Step (tr.state t) a (tr.state (t + 1))) (label : tr.action t = a)
    (source : (tr.state t).scanners p = before)
    (edge : ScanEdge p (tr.state t) before a after) (within : b ≤ t) (old : ArmInv tr p b t before) :
    ArmInv tr p b (t + 1) after := by
  have dieArm {x : Action n m Val} (act : tr.action t = x)
      (different : ∀ w, x ≠ .scanArmWrite p w) :
      ∀ w, tr.action t ≠ .scanArmWrite p w := by simpa [act] using different
  cases edge with
  | other different =>
    apply arm_inv_stable_advance _ old
    apply dieArm label
    intro w equal
    exact different (by rw [equal]; rfl)
  | start _ | retry _ _ =>
    intro w
    trivial
  | close _ | clean _ _ | borrow _ _ =>
    trivial
  | @armRead marked slots writer pending =>
    intro w
    by_cases same : w = writer
    · subst w
      rw [updateAt_self]
      exact ⟨t, within, Nat.lt_succ_self _, label, rfl, fun i lo hi => by omega⟩
    · rw [updateAt_ne _ _ _ _ same]
      exact SlotHistory.advance (old w) (dieArm label (by intro w h; cases h) w)
  | @armWrite marked slots writer bit sampled =>
    intro w
    by_cases same : w = writer
    · subst w
      rw [updateAt_self]
      have previously := old writer
      rw [sampled] at previously
      exact ⟨t, Nat.lt_succ_self _, previously, label,
        step.scanArmWrite_probe source sampled, fun i lo hi => by omega⟩
    · rw [updateAt_ne _ _ _ _ same]
      apply SlotHistory.advance (old w)
      rw [label]
      exact fun equal => same (Action.scanArmWrite.inj equal).2.symm
  | @beginFirst marked slots armed ready =>
    intro w
    have found := old w
    rw [ready w] at found
    exact ProbeArmed.advance found (dieArm label (by intro w h; cases h) w)
  | readFirst | beginSecond | readSecond =>
    intro w
    exact ProbeArmed.advance (old w) (dieArm label (by intro w h; cases h) w)

private theorem Trace.window_no_arm {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {w : WriterId n} {start finish : Nat}
    (noArm : ∀ i, start ≤ i → i < finish → tr.action i ≠ .scanArmWrite p w) :
    ∀ a ∈ tr.window start (finish - start), a ≠ .scanArmWrite p w := by
  intro a member
  obtain ⟨i, lo, hi, label⟩ := tr.window_member start (finish - start) member
  exact label ▸ noArm i lo (by omega)

private theorem Trace.dirty_component_publication {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {attempt t : Nat} (bound : t ≤ tr.length) {marked armed : WriterId n → Bool}
    {first full : WriterId n → PubReg n m Val} {second : WriterId n → Option (PubReg n m Val)}
    (collect : CollectInv tr p t (.collect2 marked armed first second))
    (arming : ArmInv tr p attempt t (.collect2 marked armed first second))
    (ready : ∀ w, second w = some (full w))
    (w : WriterId n) (dirty : writerMoved p (armed w) (first w) (full w) = true) :
    ∃ read secondRead publication, attempt ≤ read ∧ read ≤ publication ∧ publication < secondRead ∧ secondRead < t ∧
      tr.action read = .scanArmRead p w ∧ tr.action publication = .publish w ∧
      tr.action secondRead = .scanCollect2 p w ∧ (tr.state secondRead).pub w = full w := by
  obtain ⟨b, c, bBefore, cut, through, firstReads, secondReads⟩ := collect
  obtain ⟨write, wt, ⟨read, readAfter, rwBefore, armRead, sampledBit, noArmBefore⟩, armWrite, bitValue, noArmAfter⟩ := arming w
  obtain ⟨left, leftLo, leftHi, _, storedFirst⟩ := firstReads w
  obtain ⟨right, rightLo, rightHi, readSecond, storedSecond⟩ := secondReads w (full w) (ready w)
  have armedBeforeFirst : write < b := by
    by_contra! tooLate
    exact through.noWrites write tooLate wt w armWrite
  have starts := tr.exec_between (show read ≤ write by omega) (show write ≤ tr.length by omega)
  have arm := tr.valid write (by omega)
  rw [armWrite] at arm
  have firstWindow := tr.exec_between (show write + 1 ≤ left by omega) (show left ≤ tr.length by omega)
  have secondWindow := tr.exec_between (show left ≤ right by omega) (show right ≤ tr.length by omega)
  have dirtyActual : writerMoved p ((tr.state read).pub w |>.handshake p)
      ((tr.state left).pub w) ((tr.state right).pub w) = true := by
    rw [sampledBit, storedFirst, storedSecond]
    exact dirty
  obtain ⟨_, a, member, actionIsWrite⟩ := starts.dirty_implies_publication
    (tr.window_no_arm (fun i lo hi => by
      by_cases same : i = read
      · subst i
        rw [armRead]
        intro h
        cases h
      · exact noArmBefore i (by omega) hi))
    arm (bitValue.trans sampledBit.symm) firstWindow
    (tr.window_no_arm (fun i lo hi => noArmAfter i (by omega) (by omega))) secondWindow
    (tr.window_no_arm (fun i lo hi => noArmAfter i (by omega) (by omega))) dirtyActual
  subst a
  rcases List.mem_append.mp member with beforeSecond | duringSecond
  · rcases List.mem_append.mp beforeSecond with beforeStep | between
    · rcases List.mem_append.mp beforeStep with initial | armStep
      · obtain ⟨i, lo, hi, act⟩ := tr.window_member read (write - read) initial
        exact ⟨read, right, i, readAfter, lo, by omega, rightHi, armRead, act, readSecond, storedSecond⟩
      · have impossible := List.mem_singleton.mp armStep
        cases impossible
    · obtain ⟨i, lo, hi, act⟩ := tr.window_member (write + 1) (left - (write + 1)) between
      exact ⟨read, right, i, readAfter, by omega, by omega, rightHi, armRead, act, readSecond, storedSecond⟩
  · obtain ⟨i, lo, hi, act⟩ := tr.window_member left (right - left) duringSecond
    exact ⟨read, right, i, readAfter, by omega, by omega, rightHi, armRead, act, readSecond, storedSecond⟩

private def ScanPhase.marks {n m : Nat} {Val : Type} : ScanPhase n m Val → Option (WriterId n → Bool)
  | .arming marked _ | .collect1 marked .. | .collect2 marked .. => some marked
  | .idle | .finished _ => none

private structure AttemptOrigin {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (call attempt t : Nat) (marked : WriterId n → Bool) : Prop where
  requested : tr.action call |>.StartsScan p
  afterCall : call < attempt
  began : attempt ≤ t
  sameCall : ∀ i, call < i → i < t → ¬ (tr.action i).StartsScan p
  observed : ∀ w, marked w = true →
    ∃ publication, call < publication ∧ publication < attempt ∧ tr.action publication = .publish w

private theorem AttemptOrigin.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {call attempt t : Nat} {marked : WriterId n → Bool}
    (known : AttemptOrigin tr p call attempt t marked)
    (next : ¬ (tr.action t).StartsScan p) :
    AttemptOrigin tr p call attempt (t + 1) marked := by
  refine ⟨known.requested, known.afterCall, by have := known.began; omega, ?_, known.observed⟩
  intro i after before
  by_cases earlier : i < t
  · exact known.sameCall i after earlier
  have same : i = t := by omega
  subst i
  exact next

private def AttemptInv {n m : Nat} {Val : Type} (tr : Trace n m Val) (p : Port n m) (t : Nat)
    (phase : ScanPhase n m Val) : Prop :=
  match phase.marks with
  | none => True
  | some marked => ∃ call attempt, AttemptOrigin tr p call attempt t marked ∧ ArmInv tr p attempt t phase

private theorem attempt_inv_edge {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {t : Nat} {a : Action n m Val} {before after : ScanPhase n m Val}
    (bound : t < tr.length) (step : Step (tr.state t) a (tr.state (t + 1)))
    (label : tr.action t = a) (source : (tr.state t).scanners p = before)
    (edge : ScanEdge p (tr.state t) before a after)
    (collected : CollectInv tr p t before) (old : AttemptInv tr p t before) :
    AttemptInv tr p (t + 1) after := by
  have keep {before after : ScanPhase n m Val}
      (same : before.marks = after.marks)
      (noStart : ¬ (tr.action t).StartsScan p)
      (advance : ∀ b ≤ t, ArmInv tr p b t before → ArmInv tr p b (t + 1) after)
      (old : AttemptInv tr p t before) : AttemptInv tr p (t + 1) after := by
    unfold AttemptInv at old ⊢
    rw [← same]
    cases marked : before.marks with
    | none => trivial
    | some marks =>
      rw [marked] at old
      obtain ⟨call, b, origin, arming⟩ := old
      exact ⟨call, b, origin.advance noStart, advance b origin.began arming⟩
  have advance (b : Nat) (within : b ≤ t) :
      ArmInv tr p b t before → ArmInv tr p b (t + 1) after :=
    arm_inv_edge step label source edge within
  cases edge with
  | start opened =>
    refine ⟨t, t + 1, ⟨label.symm ▸ opened, Nat.lt_succ_self _, Nat.le_refl _, ?_, ?_⟩, ?_⟩
    · intro i after before
      omega
    · intro w marked
      cases marked
    · intro w
      trivial
  | close _ | clean _ _ | borrow _ _ =>
    trivial
  | @retry marked armed first second full marked' ready decision =>
    obtain ⟨call, b, origin, arming⟩ := old
    have quiet : ¬ (tr.action t).StartsScan p := by rw [label]; intro h; cases h
    have carry := origin.advance quiet
    refine ⟨call, t + 1, ⟨origin.requested, by have := origin.afterCall; have := origin.began; omega,
      Nat.le_refl _, carry.sameCall, ?_⟩, ?_⟩
    · intro w markedNow
      by_cases prev : marked w = true
      · obtain ⟨i, lo, hi, wrote⟩ := origin.observed w prev
        exact ⟨i, lo, by have := origin.began; omega, wrote⟩
      · have moved : writerMoved p (armed w) (first w) (full w) = true := by
          rw [(decideAttempt_retry decision).1] at markedNow
          cases h : marked w <;> simp_all
        obtain ⟨read, secondRead, i, atAttempt, lo, hi, before, _, wrote, _, _⟩ :=
          tr.dirty_component_publication (Nat.le_of_lt bound) collected arming ready w moved
        exact ⟨i, by have := origin.afterCall; omega, by omega, wrote⟩
    · intro w
      trivial
  | other different =>
    apply keep (by rfl) _ advance old
    rw [label]
    exact fun starts => different starts.owner
  | armRead | armWrite | beginFirst | readFirst | beginSecond | readSecond =>
    apply keep (by rfl) _ advance old
    rw [label]
    intro h
    cases h

private theorem Trace.attempt_provenance {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (inactive : (tr.state 0).scanners p = .idle) :
    ∀ t ≤ tr.length, AttemptInv tr p t ((tr.state t).scanners p) := by
  intro t
  induction t with
  | zero => intro _; rw [inactive]; trivial
  | succ t ih =>
    intro bound
    have step := tr.valid t (by omega)
    exact attempt_inv_edge (by omega) step rfl rfl (step.at_scan_port p)
      (tr.collect_provenance p inactive t (by omega)) (ih (by omega))

/-- Locate the latest real publication before a sample. Its exact record is
the one read by the scanner, regardless of reuse of either metadata bit. -/
theorem Trace.last_word_publication {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (w : WriterId n) {start finish : Nat} (bound : finish ≤ tr.length)
    (hasPublication : ∃ i, start ≤ i ∧ i < finish ∧ tr.action i = .publish w) :
    ∃ i, start ≤ i ∧ i < finish ∧ tr.action i = .publish w ∧
      (tr.state (i + 1)).pub w = (tr.state finish).pub w ∧
      ∀ j, i < j → j < finish → tr.action j ≠ .publish w := by
  induction finish with
  | zero =>
    obtain ⟨i, _, before, _⟩ := hasPublication
    omega
  | succ finish ih =>
    classical
    by_cases writes : tr.action finish = .publish w
    · obtain ⟨i, lo, hi, _⟩ := hasPublication
      exact ⟨finish, by omega, Nat.lt_succ_self _, writes, rfl, fun j lo hi => by omega⟩
    · have earlier : ∃ i, start ≤ i ∧ i < finish ∧ tr.action i = .publish w := by
        obtain ⟨i, lo, hi, wrote⟩ := hasPublication
        have ne : i ≠ finish := fun h => writes (h ▸ wrote)
        exact ⟨i, lo, by omega, wrote⟩
      obtain ⟨i, lo, hi, wrote, word, last⟩ := ih (by omega) earlier
      have unchanged := (tr.valid finish (by omega)).pub_eq_of_ne_publish writes
      refine ⟨i, lo, by omega, wrote, word.trans unchanged.symm, ?_⟩
      intro j after before
      by_cases same : j = finish
      · subst j
        exact writes
      · exact last j after (by omega)


private theorem Step.borrow_result {n m : Nat} {Val : Type} {s t : State n m Val}
    {p : Port n m} {donor : WriterId n} (step : Step s (.scanDecideBorrow p donor) t) :
    ∃ marked armed first second full view,
      s.scanners p = .collect2 marked armed first second ∧
      (∀ w, second w = some (full w)) ∧ decideAttempt p marked armed first full = .borrow donor view ∧
      t.scanners p = .finished view := by
  cases step with
  | scanDecideBorrow _ _ _ _ _ _ _ _ phase ready result =>
    exact ⟨_, _, _, _, _, _, phase, ready, result, by simp⟩

/-- The two actual publications that justify borrowing and the exact
publication record from which the returned view was obtained. -/
structure BorrowSources {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (donor : WriterId n) (decision call earlier later read : Nat)
    (view : WriterId n → Val) : Prop where
  callAction : (tr.action call).StartsScan p
  latestCall : ∀ i, call < i → i < decision → ¬ (tr.action i).StartsScan p
  afterCall : call < earlier
  differentPublications : earlier < later
  afterWrite : later < read
  beforeDecision : read < decision
  firstWrite : tr.action earlier = .publish donor
  secondWrite : tr.action later = .publish donor
  observedRead : tr.action read = .scanCollect2 p donor
  recordPreserved : (tr.state (later + 1)).pub donor = (tr.state read).pub donor
  returnedView : view = ((tr.state (later + 1)).pub donor).snap
  finished : (tr.state (decision + 1)).scanners p = .finished view

/-- Borrowing has two distinct publication witnesses within the current
scan, and returns the view stored by the later publication. -/
theorem Trace.borrow_decision_has_sources {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (inactive : (tr.state 0).scanners p = .idle) {t : Nat} {donor : WriterId n}
    (bound : t < tr.length) (borrows : tr.action t = .scanDecideBorrow p donor) :
    ∃ call earlier later read view, BorrowSources tr p donor t call earlier later read view := by
  have step := tr.valid t bound
  rw [borrows] at step
  obtain ⟨marked, armed, first, second, full, view, phase, ready, decision, finished⟩ := step.borrow_result
  have collect := tr.collect_provenance p inactive t (Nat.le_of_lt bound)
  have attempts := tr.attempt_provenance p inactive t (Nat.le_of_lt bound)
  rw [phase] at collect attempts
  obtain ⟨call, attempt, origin, arm⟩ := attempts
  obtain ⟨moved, markedDonor, _, value⟩ := decideAttempt_borrow decision
  obtain ⟨earlier, afterCall, firstAttempt, firstWrite⟩ := origin.observed donor markedDonor
  obtain ⟨armRead, read, witnessed, attemptLo, armLo, seen, before, _, witnessWrite, readLabel, record⟩ :=
    tr.dirty_component_publication (Nat.le_of_lt bound) collect arm ready donor moved
  obtain ⟨later, lower, afterWrite, secondWrite, exactWord, _⟩ :=
    tr.last_word_publication donor (start := attempt) (by omega) ⟨witnessed, by omega, seen, witnessWrite⟩
  refine ⟨call, earlier, later, read, view, ⟨origin.requested, origin.sameCall, afterCall,
    by omega, afterWrite, before, firstWrite, secondWrite, readLabel, exactWord, ?_, finished⟩⟩
  rw [exactWord, record]
  exact value


/-- A local instruction that returns a snapshot vector to its caller or
saves it for an embedded update. -/
inductive Action.DecidesScan {n m : Nat} {Val : Type} : Action n m Val → Port n m → Prop
  | clean (p : Port n m) : DecidesScan (.scanDecideClean p) p
  | borrow (p : Port n m) (w : WriterId n) : DecidesScan (.scanDecideBorrow p w) p

private structure OpenScan {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (lo call t : Nat) : Prop where
  afterIdle : lo ≤ call
  beforeCurrent : call < t
  request : (tr.action call).StartsScan p
  active : ∀ i, call < i → i ≤ t → (tr.state i).scanners p ≠ .idle

private theorem OpenScan.advance {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {lo call t : Nat} (openCall : OpenScan tr p lo call t)
    (next : (tr.state (t + 1)).scanners p ≠ .idle) : OpenScan tr p lo call (t + 1) := by
  refine ⟨openCall.afterIdle, Nat.lt_trans openCall.beforeCurrent (Nat.lt_succ_self _), openCall.request, ?_⟩
  intro i after bound
  by_cases earlier : i ≤ t
  · exact openCall.active i after earlier
  have same : i = t + 1 := by omega
  subst i
  exact next

private def LifetimeInv {n m : Nat} {Val : Type} (tr : Trace n m Val) (p : Port n m) (lo t : Nat) :
    ScanPhase n m Val → Prop
  | .idle => True
  | .finished view =>
    ∃ call decision, OpenScan tr p lo call t ∧ call < decision ∧ decision < t ∧
      (tr.action decision).DecidesScan p ∧ (tr.state (decision + 1)).scanners p = .finished view
  | .arming .. | .collect1 .. | .collect2 .. => ∃ call, OpenScan tr p lo call t

private theorem lifetime_inv_edge {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {p : Port n m} {lo t : Nat} {a : Action n m Val} {before after : ScanPhase n m Val}
    (within : lo ≤ t) (label : tr.action t = a)
    (target : (tr.state (t + 1)).scanners p = after)
    (edge : ScanEdge p (tr.state t) before a after) (old : LifetimeInv tr p lo t before) :
    LifetimeInv tr p lo (t + 1) after := by
  have keepOpen (notIdle : after ≠ .idle) {call} (openCall : OpenScan tr p lo call t) :
      OpenScan tr p lo call (t + 1) :=
    openCall.advance (fun h => notIdle (target.symm.trans h))
  cases edge with
  | other _ =>
    generalize eqPhase : (tr.state t).scanners p = phase at old target ⊢
    cases phase with
    | idle => trivial
    | finished view =>
      obtain ⟨call, decision, openCall, sinceCall, before, act, stored⟩ := old
      exact ⟨call, decision, openCall.advance (by rw [target]; intro h; cases h), sinceCall,
        by omega, act, stored⟩
    | arming | collect1 | collect2 =>
      obtain ⟨call, openCall⟩ := old
      exact ⟨call, openCall.advance (by rw [target]; intro h; cases h)⟩
  | start opened =>
    refine ⟨t, ⟨within, Nat.lt_succ_self _, label.symm ▸ opened, ?_⟩⟩
    intro i after before
    have eq : i = t + 1 := by omega
    subst i
    rw [target]
    intro h
    cases h
  | close _ => trivial
  | clean _ _ =>
    obtain ⟨call, alive⟩ := old
    exact ⟨call, t, keepOpen (by intro h; cases h) alive, alive.beforeCurrent, Nat.lt_succ_self _,
      label.symm ▸ Action.DecidesScan.clean p, target⟩
  | borrow _ _ =>
    obtain ⟨call, alive⟩ := old
    exact ⟨call, t, keepOpen (by intro h; cases h) alive, alive.beforeCurrent, Nat.lt_succ_self _,
      label.symm ▸ Action.DecidesScan.borrow p _, target⟩
  | armRead | armWrite | beginFirst | readFirst | beginSecond | readSecond | retry =>
    obtain ⟨call, alive⟩ := old
    exact ⟨call, keepOpen (by intro h; cases h) alive⟩

private theorem Trace.scan_lifetime {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) {lo : Nat} (initial : (tr.state lo).scanners p = .idle) :
    ∀ i, lo ≤ i → i ≤ tr.length → LifetimeInv tr p lo i ((tr.state i).scanners p) := by
  intro i
  induction i with
  | zero =>
    intro lower _
    have eq : lo = 0 := by omega
    subst lo
    rw [initial]
    trivial
  | succ i ih =>
    intro lower bound
    by_cases atStart : lo = i + 1
    · rw [← atStart, initial]
      trivial
    have step := tr.valid i (by omega)
    exact lifetime_inv_edge (by omega) rfl rfl (step.at_scan_port p) (ih (by omega) (by omega))

private theorem Step.published_snapshot {n m : Nat} {Val : Type} {s t : State n m Val} {w : WriterId n}
    (step : Step s (.publish w) t) :
    s.scanners (.inl w) = .finished (t.pub w).snap ∧ t.scanners (.inl w) = .idle := by
  cases step with
  | publish _ _ _ _ _ phase =>
    simpa using phase

/-- Two publications by the same writer enclose the start and finish of
the embedded scan that computed the later publication's stored view. -/
theorem Trace.embedded_scan_between_publications {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (w : WriterId n) {earlier later : Nat} (order : earlier < later) (bound : later < tr.length)
    (first : tr.action earlier = .publish w) (second : tr.action later = .publish w) :
    ∃ start decision, earlier < start ∧ start < decision ∧ decision < later ∧
      tr.action start = .startEmbeddedScan w ∧ (tr.action decision).DecidesScan (.inl w) ∧
      (tr.state (decision + 1)).scanners (.inl w) =
        .finished (((tr.state (later + 1)).pub w).snap) := by
  have firstStep := tr.valid earlier (by omega : earlier < tr.length)
  have secondStep := tr.valid later bound
  rw [first] at firstStep
  rw [second] at secondStep
  obtain ⟨finished, _⟩ := secondStep.published_snapshot
  have lifetime := tr.scan_lifetime (.inl w) firstStep.published_snapshot.2 later (by omega) (by omega)
  rw [finished] at lifetime
  obtain ⟨start, decision, alive, sinceCall, beforeWrite, decided, stored⟩ := lifetime
  have embeddedLabel {a : Action n m Val} (starts : a.StartsScan (.inl w)) :
      a = .startEmbeddedScan w := by
    cases starts
    rfl
  have entered := embeddedLabel alive.request
  exact ⟨start, decision, alive.afterIdle, sinceCall, beforeWrite, entered, decided, stored⟩


private theorem Action.DecidesScan.labels {n m : Nat} {Val : Type} {a : Action n m Val}
    {p : Port n m} (decides : a.DecidesScan p) :
    a = .scanDecideClean p ∨ ∃ w, a = .scanDecideBorrow p w := by
  cases decides with
  | clean p => exact Or.inl rfl
  | borrow p w => exact Or.inr ⟨w, rfl⟩

/-- Every actual bounded scan decision returns a view valid at a physical
cut in the current scan interval. Recursive borrowing is resolved along
strictly earlier embedded scan decisions. -/
theorem Trace.decision_at_cut {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (initialized : ∀ p, (tr.state 0).scanners p = .idle) :
    ∀ t, t < tr.length → ∀ p, (tr.action t).DecidesScan p →
      ∃ c ≤ t, (∀ start, start < t → (tr.action start).StartsScan p → start < c) ∧
        (tr.state (t + 1)).scanners p = .finished (fun w => ((tr.state c).pub w).value) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t previous =>
    intro bound p decided
    rcases decided.labels with clean | ⟨w, borrows⟩
    · exact tr.clean_decision_at_cut p (initialized p) bound clean
    · obtain ⟨call, earlier, later, read, view, source⟩ :=
        tr.borrow_decision_has_sources p (initialized p) bound borrows
      have laterBounds : later < tr.length :=
        Nat.lt_trans source.afterWrite (Nat.lt_trans source.beforeDecision bound)
      obtain ⟨embedded, donor, startsAfter, finishes, beforeWrite, opened, donorDecision, saved⟩ :=
        tr.embedded_scan_between_publications w source.differentPublications laterBounds
          source.firstWrite source.secondWrite
      have donorEarlier : donor < t :=
        Nat.lt_trans beforeWrite (Nat.lt_trans source.afterWrite source.beforeDecision)
      obtain ⟨c, cutBefore, afterAnyStart, stored⟩ :=
        previous donor donorEarlier (Nat.lt_trans donorEarlier bound) (.inl w) donorDecision
      have withinDonor : embedded < c := afterAnyStart embedded finishes (opened ▸ Action.StartsScan.embedded w)
      have borrowedValue : view = fun k => ((tr.state c).pub k).value :=
        source.returnedView.trans (ScanPhase.finished.inj (saved.symm.trans stored))
      refine ⟨c, Nat.le_trans cutBefore (Nat.le_of_lt donorEarlier), ?_, ?_⟩
      · intro start before enters
        have noLater : start ≤ call := by
          by_contra! laterCall
          exact source.latestCall start laterCall before enters
        exact Nat.lt_of_le_of_lt noLater (Nat.lt_trans source.afterCall (Nat.lt_trans startsAfter withinDonor))
      · rw [source.finished, borrowedValue]


private theorem Step.external_reply_result {n m : Nat} {Val : Type}
    {s t : State n m Val} {q : ExtScannerId m} (step : Step s (.completeExternalScan q) t) :
    ∃ answered, s.scanners (.inr q) = .finished answered ∧ t.scanners (.inr q) = .idle := by
  cases step with
  | completeExternalScan _ result ready => exact ⟨result, ready, by simp⟩

private theorem Action.StartsScan.external_label {n m : Nat} {Val : Type}
    {a : Action n m Val} {q : ExtScannerId m} (starts : a.StartsScan (.inr q)) :
    a = .startExternalScan q := by
  cases starts
  rfl

/-- The snapshot returned by a particular external scan has a state cut
between its own invocation and response. The port remains active between
those events. -/
theorem Trace.external_reply_at_cut {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (initialized : ∀ p, (tr.state 0).scanners p = .idle)
    {q : ExtScannerId m} {t : Nat} (bound : t < tr.length)
    (reply : tr.action t = .completeExternalScan q) :
    ∃ call cut, call < cut ∧ cut < t ∧ tr.action call = .startExternalScan q ∧
      (∀ i, call < i → i ≤ t → (tr.state i).scanners (.inr q) ≠ .idle) ∧
      (tr.state t).scanners (.inr q) = .finished (fun w => ((tr.state cut).pub w).value) := by
  have step := tr.valid t bound
  rw [reply] at step
  obtain ⟨view, finished, _⟩ := step.external_reply_result
  have lifetime := tr.scan_lifetime (.inr q) (initialized (.inr q)) t (Nat.zero_le _) (Nat.le_of_lt bound)
  rw [finished] at lifetime
  obtain ⟨call, decision, openCall, sinceCall, beforeReply, decided, saved⟩ := lifetime
  obtain ⟨cut, atDecision, afterAnyStart, cutValue⟩ :=
    tr.decision_at_cut initialized decision (Nat.lt_trans beforeReply bound) (.inr q) decided
  have sameView := ScanPhase.finished.inj (saved.symm.trans cutValue)
  exact ⟨call, cut, afterAnyStart call sinceCall openCall.request, Nat.lt_of_le_of_lt atDecision beforeReply,
    openCall.request.external_label, openCall.active, finished.trans (congrArg ScanPhase.finished sameView)⟩


private def WriterPhase.input? {n m : Nat} {Val : Type} : WriterPhase n m Val → Option Val
  | .idle => none
  | .sampling input _ | .scanning input _ => some input

private inductive WriterInputEdge {n m : Nat} {Val : Type} (w : WriterId n) :
    Option Val → Action n m Val → Option Val → Prop where
  | same {a input} (neverStarts : ∀ x, a ≠ .startUpdate w x) (neverPublishes : a ≠ .publish w) :
      WriterInputEdge w input a input
  | invoked (input : Val) : WriterInputEdge w none (.startUpdate w input) (some input)
  | close (input : Val) : WriterInputEdge w (some input) (.publish w) none

private theorem Step.writer_input_edge {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    (step : Step s a t) (w : WriterId n) :
    WriterInputEdge w (s.writers w).input? a (t.writers w).input? := by
  have same {a : Action n m Val} {k : WriterId n} {phase : WriterPhase n m Val}
      (ne : w ≠ k) (notInv : ∀ v, a ≠ .startUpdate w v) (notPub : a ≠ .publish w) :
      WriterInputEdge w (s.writers w).input? a (updateAt s.writers k phase w).input? := by
    rw [updateAt_ne _ _ _ _ ne]
    exact .same notInv notPub
  cases step with
  | startUpdate k input idle _ =>
    by_cases eq : w = k
    · subst w
      simpa [idle, WriterPhase.input?] using WriterInputEdge.invoked (w := k) (m := m) input
    · apply same eq _ (by intro h; cases h)
      intro v h
      exact eq (Action.startUpdate.inj h).1.symm
  | publish k value bits view phase ready =>
    by_cases eq : w = k
    · subst w
      simpa [phase, WriterPhase.input?] using (WriterInputEdge.close (m := m) (w := k) value)
    · apply same eq (by intro v h; cases h)
      exact fun h => eq (Action.publish.inj h).symm
  | sampleProbe k p value saved phase pending =>
    by_cases eq : w = k
    · subst w
      simpa [phase, WriterPhase.input?] using
        (WriterInputEdge.same (w := k) (a := .sampleProbe k p) (input := some value)
          (by intro v h; cases h) (by intro h; cases h))
    · exact same eq (by intro v h; cases h) (by intro h; cases h)
  | startEmbeddedScan k value saved bits phase done idle =>
    by_cases eq : w = k
    · subst w
      simpa [phase, WriterPhase.input?] using
        (WriterInputEdge.same (w := k) (a := .startEmbeddedScan k) (input := some value)
          (by intro v h; cases h) (by intro h; cases h))
    · exact same eq (by intro v h; cases h) (by intro h; cases h)
  | _ => exact .same (by intro v h; cases h) (by intro h; cases h)

private def WriterInv {n m : Nat} {Val : Type} (tr : Trace n m Val) (w : WriterId n) (t : Nat) :
    Option Val → Prop
  | none => True
  | some input =>
    ∃ call, call < t ∧ tr.action call = .startUpdate w input ∧
      ∀ i, call < i → i ≤ t → ((tr.state i).writers w).input? = some input

private theorem writer_inv_edge {n m : Nat} {Val : Type} {tr : Trace n m Val} {w : WriterId n}
    {t : Nat} {a : Action n m Val} {before after : Option Val}
    (label : tr.action t = a) (next : ((tr.state (t + 1)).writers w).input? = after)
    (edge : WriterInputEdge w before a after) (inv : WriterInv tr w t before) :
    WriterInv tr w (t + 1) after := by
  cases edge with
  | invoked input =>
    refine ⟨t, Nat.lt_succ_self _, label, ?_⟩
    intro i lo hi
    have same : i = t + 1 := by omega
    subst i
    exact next
  | close _ => trivial
  | same _ _ =>
    cases before with
    | none => trivial
    | some input =>
      obtain ⟨call, prior, starts, active⟩ := inv
      refine ⟨call, by omega, starts, ?_⟩
      intro i lo hi
      by_cases earlier : i ≤ t
      · exact active i lo earlier
      · have same : i = t + 1 := by omega
        subst i
        exact next

private theorem Trace.writer_provenance {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (w : WriterId n) (idle : (tr.state 0).writers w = .idle) :
    ∀ t ≤ tr.length, WriterInv tr w t ((tr.state t).writers w).input? := by
  intro t
  induction t with
  | zero => intro _; rw [idle]; trivial
  | succ t ih =>
    intro bound
    have step := tr.valid t (by omega)
    exact writer_inv_edge rfl rfl (step.writer_input_edge w) (ih (by omega))

private theorem Step.publish_value {n m : Nat} {Val : Type} {s t : State n m Val} {w : WriterId n}
    (step : Step s (.publish w) t) :
    (s.writers w).input? = some (t.pub w).value ∧
      (fun k => (t.pub k).value) =
        updateAt (fun k => (s.pub k).value) w (t.pub w).value := by
  cases step with
  | publish _ value _ _ localPhase _ =>
    constructor
    · simp [localPhase, WriterPhase.input?]
    · funext k
      by_cases same : k = w
      · subst k; simp
      · simp [same]

/-- Each update publishes the argument of the matching invocation, and
only that publication changes the abstract component. -/
theorem Trace.publication_matches_call {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (w : WriterId n) (idle : (tr.state 0).writers w = .idle) {t : Nat} (bound : t < tr.length)
    (publish : tr.action t = .publish w) :
    ∃ call < t, tr.action call = .startUpdate w ((tr.state (t + 1)).pub w).value ∧
      (∀ i, call < i → i ≤ t → ((tr.state i).writers w).input? = some ((tr.state (t + 1)).pub w).value) ∧
      (fun k => ((tr.state (t + 1)).pub k).value) =
        updateAt (fun k => ((tr.state t).pub k).value) w ((tr.state (t + 1)).pub w).value := by
  have step := tr.valid t bound
  rw [publish] at step
  have origin := tr.writer_provenance w idle t (Nat.le_of_lt bound)
  obtain ⟨matched, changes⟩ := step.publish_value
  rw [matched] at origin
  obtain ⟨call, before, starts, active⟩ := origin
  exact ⟨call, before, starts, active, changes⟩


inductive Action.BeginsCall {n m : Nat} {Val : Type} : Action n m Val → Port n m → Prop
  | update (w : WriterId n) (value : Val) : BeginsCall (.startUpdate w value) (.inl w)
  | scan (q : ExtScannerId m) : BeginsCall (.startExternalScan q) (.inr q)

inductive Action.EndsCall {n m : Nat} {Val : Type} : Action n m Val → Port n m → Prop
  | update (w : WriterId n) : EndsCall (.publish w) (.inl w)
  | scan (q : ExtScannerId m) : EndsCall (.completeExternalScan q) (.inr q)

private def ScanPhase.busy {n m : Nat} {Val : Type} : ScanPhase n m Val → Bool
  | .idle => false
  | _ => true

private def State.busy {n m : Nat} {Val : Type} (s : State n m Val) : Port n m → Bool
  | .inl w => (s.writers w).input?.isSome
  | .inr q => (s.scanners (.inr q)).busy

private inductive CallEdge {n m : Nat} {Val : Type} (p : Port n m) : Bool → Action n m Val → Bool → Prop
  | same (busy : Bool) (a : Action n m Val) : CallEdge p busy a busy
  | enter {a} : a.BeginsCall p → CallEdge p false a true
  | exit {a} : a.EndsCall p → CallEdge p true a false

private theorem Step.call_edge {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    (step : Step s a t) (p : Port n m) : CallEdge p (s.busy p) a (t.busy p) := by
  cases p with
  | inl w =>
    have edge := step.writer_input_edge w
    change CallEdge (.inl w) (s.writers w).input?.isSome a (t.writers w).input?.isSome
    generalize beforeEq : (s.writers w).input? = before at edge ⊢
    generalize afterEq : (t.writers w).input? = after at edge ⊢
    cases edge with
    | same _ _ => exact .same _ _
    | invoked value => exact .enter (.update w value)
    | close _ => exact .exit (.update w)
  | inr q =>
    have edge := step.at_scan_port (.inr q)
    change CallEdge (.inr q) (s.scanners (.inr q)).busy a (t.scanners (.inr q)).busy
    generalize beforeEq : s.scanners (.inr q) = before at edge ⊢
    generalize afterEq : t.scanners (.inr q) = after at edge ⊢
    cases edge with
    | start begins => cases begins; exact .enter (.scan q)
    | close ends => cases ends; exact .exit (.scan q)
    | _ => exact .same _ _

private theorem Step.begin_sets_busy {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    {p : Port n m} (step : Step s a t) (begins : a.BeginsCall p) :
    s.busy p = false ∧ t.busy p = true := by
  cases begins with
  | update w v => cases step; simp_all [State.busy, WriterPhase.input?]
  | scan q => cases step; simp_all [State.busy, ScanPhase.busy]

private theorem Step.end_clears_busy {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    {p : Port n m} (step : Step s a t) (ends : a.EndsCall p) :
    s.busy p = true ∧ t.busy p = false := by
  cases ends with
  | update w => cases step; simp_all [State.busy, WriterPhase.input?]
  | scan q => cases step; simp_all [State.busy, ScanPhase.busy]

private theorem CallEdge.returns_when_idle {n m : Nat} {Val : Type} {p : Port n m}
    {a : Action n m Val} (transition : CallEdge p true a false) : a.EndsCall p := by
  cases transition with
  | exit ends => exact ends


def Trace.Initialized {n m : Nat} {Val : Type} (tr : Trace n m Val) : Prop :=
  ∃ values : WriterId n → Val, tr.state 0 = State.init values

abbrev SnapshotInput (Val : Type) (n : Nat) := FourTagSnapshot.OpInput Val n
abbrev SnapshotOutput (Val : Type) (n : Nat) := FourTagSnapshot.OpOutput Val n
open AtomicHistory

private def Port.number {n m : Nat} : Port n m → Nat
  | .inl w => w.val
  | .inr q => n + q.val

private theorem Port.number_injective {n m : Nat} : Function.Injective (@Port.number n m) := by
  intro p q equal
  cases p with
  | inl w =>
    cases q with
    | inl j => exact congrArg Sum.inl (Fin.ext equal)
    | inr j => have := w.isLt; simp [Port.number] at equal; omega
  | inr e =>
    cases q with
    | inl w => have := w.isLt; simp [Port.number] at equal; omega
    | inr j =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp [Port.number] at equal
      omega

private def Port.callKey {n m : Nat} (p : Port n m) (i : Nat) : Key :=
  ⟨p.number, i⟩

private def Action.boundary {n m : Nat} {Val : Type} (state : State n m Val) :
    Action n m Val → Option (Port n m × (SnapshotInput Val n ⊕ SnapshotOutput Val n))
  | .startUpdate w value => some (.inl w, .inl (.update w value))
  | .startExternalScan q => some (.inr q, .inl .scan)
  | .publish w => some (.inl w, .inr .ack)
  | .completeExternalScan q =>
    match state.scanners (.inr q) with
    | .finished view => some (.inr q, .inr (.view view))
    | _ => none
  | _ => none

private theorem Action.boundary_begins {n m : Nat} {Val : Type}
    {s : State n m Val} {a : Action n m Val} {p : Port n m} {input : SnapshotInput Val n}
    (found : a.boundary s = some (p, .inl input)) : a.BeginsCall p := by
  cases a with
  | startUpdate w value => simp [Action.boundary] at found; rcases found with ⟨rfl, rfl⟩; exact .update w value
  | startExternalScan q => simp [Action.boundary] at found; rcases found with ⟨rfl, rfl⟩; exact .scan q
  | completeExternalScan q => cases phase : s.scanners (.inr q) <;> simp [Action.boundary, phase] at found
  | _ => simp [Action.boundary] at found

private theorem Action.boundary_ends {n m : Nat} {Val : Type}
    {s : State n m Val} {a : Action n m Val} {p : Port n m} {output : SnapshotOutput Val n}
    (found : a.boundary s = some (p, .inr output)) : a.EndsCall p := by
  cases a with
  | publish w => simp [Action.boundary] at found; rcases found with ⟨rfl, rfl⟩; exact .update w
  | completeExternalScan q =>
    cases phase : s.scanners (.inr q) <;> simp [Action.boundary, phase] at found
    rcases found with ⟨rfl, rfl⟩
    exact .scan q
  | _ => simp [Action.boundary] at found

private theorem Action.BeginsCall.boundary {n m : Nat} {Val : Type}
    {a : Action n m Val} {p : Port n m} (begins : a.BeginsCall p) (s : State n m Val) :
    ∃ input, a.boundary s = some (p, .inl input) := by
  cases begins <;> exact ⟨_, rfl⟩

private theorem Step.ends_boundary {n m : Nat} {Val : Type}
    {s t : State n m Val} {a : Action n m Val} {p : Port n m}
    (step : Step s a t) (ends : a.EndsCall p) :
    ∃ output, a.boundary s = some (p, .inr output) := by
  cases ends with
  | update w => exact ⟨.ack, rfl⟩
  | scan q =>
    obtain ⟨view, ready, _⟩ := step.external_reply_result
    exact ⟨.view view, by simp [Action.boundary, ready]⟩

private structure CallWindow {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (p : Port n m) (start finish : Nat) : Prop where
  before : start < finish
  begins : (tr.action start).BeginsCall p
  active : ∀ i, start < i → i ≤ finish → (tr.state i).busy p = true

private theorem Trace.actual_response_origin {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {p : Port n m} {r : Nat} (bound : r < tr.length)
    (ends : (tr.action r).EndsCall p) : ∃ start, CallWindow tr p start r := by
  have activeAtZero :
      (∀ w, (tr.state 0).writers w = .idle) ∧ (∀ q, (tr.state 0).scanners q = .idle) := by
    obtain ⟨values, atZero⟩ := init
    rw [atZero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have give {a : Action n m Val} (ends : a.EndsCall p) :
      (∃ w, p = .inl w ∧ a = .publish w) ∨ (∃ q, p = .inr q ∧ a = .completeExternalScan q) := by
    cases ends with
    | update w => exact Or.inl ⟨w, rfl, rfl⟩
    | scan q => exact Or.inr ⟨q, rfl, rfl⟩
  rcases give ends with ⟨w, rfl, update⟩ | ⟨q, rfl, scan⟩
  · obtain ⟨i, before, begins, busy, _⟩ := tr.publication_matches_call w (activeAtZero.1 w) bound update
    exact ⟨i, before, begins.symm ▸ Action.BeginsCall.update w _,
      fun pos lo hi => by simp [State.busy, busy pos lo hi]⟩
  · obtain ⟨i, c, lo, hi, begins, busy, _⟩ := tr.external_reply_at_cut activeAtZero.2 bound scan
    refine ⟨i, by omega, begins.symm ▸ Action.BeginsCall.scan q, ?_⟩
    intro pos after before
    have alive := busy pos after before
    cases phase : (tr.state pos).scanners (.inr q) <;> simp_all [State.busy, ScanPhase.busy]

private theorem Trace.call_window_unique {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {r i j : Nat} (bound : r ≤ tr.length)
    (first : CallWindow tr p i r) (second : CallWindow tr p j r) : i = j := by
  have impossible {a b : Nat} (older : CallWindow tr p a r) (newer : CallWindow tr p b r)
      (before : a < b) : False := by
    have idle := ((tr.valid b (Nat.lt_of_lt_of_le newer.before bound)).begin_sets_busy newer.begins).1
    have busy := older.active b before newer.before.le
    exact Bool.false_ne_true (idle.symm.trans busy)
  rcases Nat.lt_trichotomy i j with before | equal | after
  · exact (impossible first second before).elim
  · exact equal
  · exact (impossible second first after).elim

noncomputable def Trace.responseStart {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {p : Port n m} (r : Fin tr.length) (ends : (tr.action r.val).EndsCall p) : Nat :=
  Classical.choose (tr.actual_response_origin init r.isLt ends)

private theorem Trace.responseStart_window {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {p : Port n m} (r : Fin tr.length) (ends : (tr.action r.val).EndsCall p) :
    CallWindow tr p (tr.responseStart init r ends) r.val :=
  Classical.choose_spec (tr.actual_response_origin init r.isLt ends)

/-- Keep the public invocations and replies, naming a call by its port
and the physical index of its invocation. -/
noncomputable def Trace.visible {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    FourTagSnapshot.TimedHistory.Visibility tr.length (SnapshotInput Val n) (SnapshotOutput Val n) :=
  fun i => match observed : (tr.action i.val).boundary (tr.state i.val) with
  | none => none
  | some (p, .inl input) => some (.invoke (p.callKey i.val) input)
  | some (p, .inr output) => some (.respond (p.callKey (tr.responseStart init i
      (Action.boundary_ends observed))) output)


private theorem Trace.visible_begin {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {i : Fin tr.length} {p : Port n m} {input : SnapshotInput Val n}
    (observed : (tr.action i.val).boundary (tr.state i.val) = some (p, .inl input)) :
    tr.visible init i = some (.invoke (p.callKey i.val) input) := by
  unfold Trace.visible
  split <;> rename_i h <;> rw [observed] at h
  · cases h
  · cases h
    rfl
  · cases h

private theorem Trace.visible_end {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {r : Fin tr.length} {p : Port n m} {out : SnapshotOutput Val n}
    (observed : (tr.action r.val).boundary (tr.state r.val) = some (p, .inr out))
    {i : Nat} (active : CallWindow tr p i r.val) :
    tr.visible init r = some (.respond (p.callKey i) out) := by
  have same := tr.call_window_unique r.isLt.le (tr.responseStart_window init r (Action.boundary_ends observed)) active
  unfold Trace.visible
  split <;> rename_i h
  · rw [observed] at h; cases h
  · rw [observed] at h; cases h
  · have equal := h
    rw [observed] at equal
    cases equal
    rw [same]

private theorem Trace.visible_begin_origin {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {i : Fin tr.length} {key : Key} {input : SnapshotInput Val n}
    (found : tr.visible init i = some (.invoke key input)) :
    ∃ p, (tr.action i.val).boundary (tr.state i.val) = some (p, .inl input) ∧ key = p.callKey i.val := by
  unfold Trace.visible at found
  split at found
  · cases found
  · cases found
    exact ⟨_, by assumption, rfl⟩
  · cases found

private theorem Trace.visible_end_origin {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) {r : Fin tr.length} {key : Key} {out : SnapshotOutput Val n}
    (found : tr.visible init r = some (.respond key out)) :
    ∃ p i, (tr.action r.val).boundary (tr.state r.val) = some (p, .inr out) ∧
      key = p.callKey i ∧ CallWindow tr p i r.val := by
  unfold Trace.visible at found
  split at found <;> rename_i h
  · cases found
  · cases found
  · cases found
    exact ⟨_, _, h, rfl, tr.responseStart_window init r (Action.boundary_ends h)⟩

private theorem Trace.response_between_invokes {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {i j : Fin tr.length} (before : i < j)
    (begins : (tr.action i.val).BeginsCall p) (next : (tr.action j.val).BeginsCall p) :
    ∃ r : Fin tr.length, i < r ∧ r < j ∧ (tr.action r.val).EndsCall p ∧ CallWindow tr p i.val r.val := by
  classical
  have idle := ((tr.valid j.val j.isLt).begin_sets_busy next).1
  have started := ((tr.valid i.val i.isLt).begin_sets_busy begins).2
  have later : i.val < j.val := before
  have existsIdle : ∃ z, i.val < z ∧ z ≤ j.val ∧ (tr.state z).busy p = false :=
    ⟨j.val, later, Nat.le_refl _, idle⟩
  let off := Nat.find existsIdle
  have offSpec := Nat.find_spec existsIdle
  have late : i.val + 1 < off := by
    have after : i.val < off := offSpec.1
    by_contra! equal
    have same : off = i.val + 1 := by omega
    have offIdle : (tr.state off).busy p = false := offSpec.2.2
    rw [same] at offIdle
    exact Bool.false_ne_true (offIdle.symm.trans started)
  let r : Fin tr.length := ⟨off - 1, by have := offSpec.2.1; have := j.isLt; omega⟩
  have below : r.val < j.val := by dsimp [r]; have := offSpec.2.1; omega
  have beforeReply : i.val < r.val := by dsimp [r]; omega
  have stays (k : Nat) (lo : i.val < k) (hi : k ≤ r.val) : (tr.state k).busy p = true := by
    have earlier : k < off := by dsimp [r] at hi; omega
    cases busy : (tr.state k).busy p with
    | true => rfl
    | false => exact (Nat.find_min existsIdle earlier ⟨lo, by have := offSpec.2.1; omega, busy⟩).elim
  have afterOff : r.val + 1 = off := by dsimp [r]; omega
  have edge := (tr.valid r.val r.isLt).call_edge p
  rw [stays r.val beforeReply (Nat.le_refl _), afterOff, offSpec.2.2] at edge
  exact ⟨r, beforeReply, below, edge.returns_when_idle, ⟨beforeReply, begins, stays⟩⟩

private theorem Trace.reply_index_unique {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {p : Port n m} {start : Nat} {r s : Fin tr.length}
    (first : CallWindow tr p start r.val) (second : CallWindow tr p start s.val)
    (endsR : (tr.action r.val).EndsCall p) (endsS : (tr.action s.val).EndsCall p) : r = s := by
  have impossible {a b : Fin tr.length} (earlier : CallWindow tr p start a.val)
      (later : CallWindow tr p start b.val) (done : (tr.action a.val).EndsCall p)
      (order : a.val < b.val) : False := by
    have off := ((tr.valid a.val a.isLt).end_clears_busy done).2
    have on := later.active (a.val + 1) (by have := earlier.before; omega) (Nat.succ_le_of_lt order)
    exact Bool.false_ne_true (off.symm.trans on)
  apply Fin.ext
  rcases Nat.lt_trichotomy r.val s.val with earlier | equal | later
  · exact (impossible first second endsR earlier).elim
  · exact equal
  · exact (impossible second first endsS later).elim

theorem Trace.raw_history_well_formed {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    FourTagSnapshot.TimedHistory.RawWellFormed (tr.visible init) := by
  constructor
  · intro i j x y atI atJ sameKey sameKind
    cases x <;> cases y <;> simp [Event.isInvocation] at sameKind
    case invoke.invoke =>
      obtain ⟨p, _, h⟩ := tr.visible_begin_origin init atI
      obtain ⟨q, _, h'⟩ := tr.visible_begin_origin init atJ
      rw [h, h'] at sameKey
      exact Fin.ext (congrArg Key.id sameKey)
    case respond.respond =>
      obtain ⟨p, start, label, h, active⟩ := tr.visible_end_origin init atI
      obtain ⟨q, start', label', h', active'⟩ := tr.visible_end_origin init atJ
      rw [h, h'] at sameKey
      have ports : p = q := Port.number_injective (congrArg Key.process sameKey)
      subst q
      have begins : start = start' := congrArg Key.id sameKey
      subst start'
      exact tr.reply_index_unique active active' (Action.boundary_ends label) (Action.boundary_ends label')
  · intro r key out found
    obtain ⟨p, start, _, rfl, active⟩ := tr.visible_end_origin init found
    let i : Fin tr.length := ⟨start, Nat.lt_trans active.before r.isLt⟩
    obtain ⟨input, label⟩ := active.begins.boundary (tr.state start)
    exact ⟨i, active.before, input, tr.visible_begin init label⟩
  · intro i j first second input next before atI atJ sameProcess
    obtain ⟨p, label, rfl⟩ := tr.visible_begin_origin init atI
    obtain ⟨q, following, rfl⟩ := tr.visible_begin_origin init atJ
    have same : p = q := Port.number_injective sameProcess
    subst q
    obtain ⟨r, after, prior, ends, active⟩ :=
      tr.response_between_invokes before (Action.boundary_begins label) (Action.boundary_begins following)
    obtain ⟨out, label⟩ := (tr.valid r.val r.isLt).ends_boundary ends
    exact ⟨r, after, prior, out, tr.visible_end init label active⟩

/-- The compressed history of actual external calls and replies. -/
noncomputable abbrev Trace.observedHistory {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    History (SnapshotInput Val n) (SnapshotOutput Val n) :=
  FourTagSnapshot.TimedHistory.history (tr.visible init)

theorem Trace.observedHistory_well_formed {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) : WellFormed (tr.observedHistory init) :=
  (tr.raw_history_well_formed init).compressed


private def State.values {n m : Nat} {Val : Type} (s : State n m Val) : WriterId n → Val :=
  fun w => (s.pub w).value

private abbrev PhysicalCall {n m : Nat} {Val : Type} {tr : Trace n m Val} (init : tr.Initialized) :=
  FourTagSnapshot.TimedHistory.PhysicalCall (tr.visible init)

/-- A completed operation tied to its real caller and physical effect.
A scan reads the prestate at its cut. An update is published atomically
at its reply and changes the state across that physical step. -/
structure CompletedEffect {n m : Nat} {Val : Type} {tr : Trace n m Val}
    (init : tr.Initialized) (r : Fin tr.length) where
  port : Port n m
  call : PhysicalCall init
  live : CallWindow tr port call.invoke.val r.val
  returns : (tr.action r.val).EndsCall port
  reply : call.reply = some r
  execution :
    (call.input = .scan ∧ call.output = .view (tr.state call.effectCut).values) ∨
    ∃ w value, call.effectCut = r.val ∧ tr.action r.val = .publish w ∧
      call.input = .update w value ∧ call.output = .ack ∧
      (tr.state (r.val + 1)).values = updateAt (tr.state r.val).values w value

private theorem Trace.update_effect {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (r : Fin tr.length) {w : WriterId n}
    (writes : tr.action r.val = .publish w) : Nonempty (CompletedEffect init r) := by
  have idle : (tr.state 0).writers w = .idle := by
    obtain ⟨values, starts⟩ := init
    rw [starts]
    rfl
  obtain ⟨i, before, dispatch, pending, changeValue⟩ := tr.publication_matches_call w idle r.isLt writes
  let port : Port n m := .inl w
  let value := ((tr.state (r.val + 1)).pub w).value
  let invoke : Fin tr.length := ⟨i, Nat.lt_trans before r.isLt⟩
  have live : CallWindow tr port i r.val := by
    refine ⟨before, dispatch.symm ▸ Action.BeginsCall.update w value, ?_⟩
    intro j lo hi
    simp [port, State.busy, pending j lo hi]
  let call : PhysicalCall init :=
    { key := port.callKey i
      input := .update w value
      output := .ack
      invoke := invoke
      reply := some r
      effectCut := r.val
      observedInvoke := tr.visible_begin init (by change (tr.action i).boundary _ = _; rw [dispatch]; rfl)
      beginsBeforeEffect := before
      observedReply := ⟨Nat.le_refl _, tr.visible_end init (by rw [writes]; rfl) live⟩ }
  exact ⟨⟨port, call, live, writes.symm ▸ Action.EndsCall.update w, rfl,
    Or.inr ⟨w, value, rfl, writes, rfl, rfl, changeValue⟩⟩⟩

private theorem Trace.scan_effect {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (r : Fin tr.length) {q : ExtScannerId m}
    (replies : tr.action r.val = .completeExternalScan q) : Nonempty (CompletedEffect init r) := by
  have idle (port : Port n m) : (tr.state 0).scanners port = .idle := by
    obtain ⟨values, starts⟩ := init
    rw [starts]
    rfl
  obtain ⟨i, cut, lo, hi, dispatch, pending, finished⟩ := tr.external_reply_at_cut idle r.isLt replies
  let port : Port n m := .inr q
  let invoke : Fin tr.length := ⟨i, by have := r.isLt; omega⟩
  have live : CallWindow tr port i r.val := by
    refine ⟨by omega, dispatch.symm ▸ Action.BeginsCall.scan q, ?_⟩
    intro j lo hi
    have active := pending j lo hi
    cases phase : (tr.state j).scanners (.inr q) <;> simp_all [port, State.busy, ScanPhase.busy]
  let call : PhysicalCall init :=
    { key := port.callKey i
      input := .scan
      output := .view (tr.state cut).values
      invoke := invoke
      reply := some r
      effectCut := cut
      observedInvoke := tr.visible_begin init (by change (tr.action i).boundary _ = _; rw [dispatch]; rfl)
      beginsBeforeEffect := lo
      observedReply := ⟨hi.le, tr.visible_end init (by rw [replies]; simp [Action.boundary, finished, port]; rfl) live⟩ }
  exact ⟨⟨port, call, live, replies.symm ▸ Action.EndsCall.scan q, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Every emitted response supplies an effect in its own call interval. -/
theorem Trace.completed_effect {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (r : Fin tr.length) {key : Key} {out : SnapshotOutput Val n}
    (observed : tr.visible init r = some (.respond key out)) : Nonempty (CompletedEffect init r) := by
  obtain ⟨p, _, boundary, _, _⟩ := tr.visible_end_origin init observed
  have casesOfReply {a : Action n m Val} (ends : a.EndsCall p) :
      (∃ w, a = .publish w) ∨ ∃ q, a = .completeExternalScan q := by
    cases ends with
    | update w => exact Or.inl ⟨w, rfl⟩
    | scan q => exact Or.inr ⟨q, rfl⟩
  rcases casesOfReply (Action.boundary_ends boundary) with ⟨w, writes⟩ | ⟨q, replies⟩
  · exact tr.update_effect init r writes
  · exact tr.scan_effect init r replies


private abbrev ReplyEffect {n m : Nat} {Val : Type} {tr : Trace n m Val} (init : tr.Initialized) :=
  Sigma (CompletedEffect init)

private abbrev ReplyEffect.call {n m : Nat} {Val : Type} {tr : Trace n m Val} {init : tr.Initialized}
    (e : ReplyEffect init) : PhysicalCall init := e.2.call

/-- Within each physical cut, scan effects read the prestate before an
update effect can change it. -/
private def ReplyEffect.slot {n m : Nat} {Val : Type} {tr : Trace n m Val} {init : tr.Initialized}
    (e : ReplyEffect init) : Nat :=
  2 * e.call.effectCut + match e.call.input with
    | .scan => 0
    | .update .. => 1

private theorem ReplyEffect.cut_eq_slot_div {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {init : tr.Initialized} (e : ReplyEffect init) : e.call.effectCut = e.slot / 2 := by
  unfold ReplyEffect.slot
  cases e.call.input <;> dsimp only <;> omega

private noncomputable def Trace.effectAt {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (r : Fin tr.length) : Option (ReplyEffect init) := by
  classical
  exact if found : Nonempty (CompletedEffect init r) then some ⟨r, Classical.choice found⟩ else none

private theorem Trace.effectAt_index {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized)
    {r : Fin tr.length} {e : ReplyEffect init} (selected : tr.effectAt init r = some e) : e.1 = r := by
  classical
  unfold Trace.effectAt at selected
  split at selected
  · cases selected
    rfl
  · cases selected

private theorem Trace.effectAt_exists {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized)
    {r : Fin tr.length} (found : Nonempty (CompletedEffect init r)) :
    ∃ e, tr.effectAt init r = some e := by
  classical
  unfold Trace.effectAt
  rw [dite_eq_left found]
  exact ⟨_, rfl⟩

private noncomputable def Trace.effects {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    List (ReplyEffect init) :=
  ((List.finRange tr.length).filterMap (tr.effectAt init)).mergeSort (fun a b => decide (a.slot ≤ b.slot))

private theorem Trace.effects_order {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    (tr.effects init).Pairwise (fun a b => a.slot ≤ b.slot) := by
  unfold Trace.effects
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun (a b : ReplyEffect init) => decide (a.slot ≤ b.slot))
      (by intro a b c ab bc; simp only [decide_eq_true_eq] at ab bc ⊢; exact ab.trans bc)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) _)

private theorem Trace.effects_at_every_reply {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized)
    {r : Fin tr.length} (found : Nonempty (CompletedEffect init r)) :
    ∃ e ∈ tr.effects init, e.1 = r := by
  obtain ⟨e, chosen⟩ := tr.effectAt_exists init found
  have member := List.mem_filterMap.mpr ⟨r, List.mem_finRange r, chosen⟩
  exact ⟨e, (List.mergeSort_perm ..).mem_iff.mpr member, tr.effectAt_index init chosen⟩

private theorem Trace.distinct_replies {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized) :
    (tr.effects init).Pairwise (fun a b => a.1 ≠ b.1) := by
  unfold Trace.effects
  apply ((List.mergeSort_perm ..).pairwise_iff (fun h => Ne.symm h)).mpr
  refine List.Pairwise.filterMap (tr.effectAt init) ?_ (List.nodup_finRange tr.length)
  intro r s different a first b second
  exact fun eq => different ((tr.effectAt_index init first).symm.trans (eq.trans (tr.effectAt_index init second)))

private theorem Action.BeginsCall.port_unique {n m : Nat} {Val : Type}
    {a : Action n m Val} {p q : Port n m} (first : a.BeginsCall p) (second : a.BeginsCall q) : p = q := by
  cases first <;> cases second <;> rfl

private theorem Trace.unique_effect_invocations {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    ((tr.effects init).map (fun e => e.call.invoke)).Nodup := by
  apply List.pairwise_map.mpr
  apply (tr.distinct_replies init).imp
  intro a b different sameInvoke
  have aLive := a.2.live
  have bLive := b.2.live
  have sameStart : a.call.invoke.val = b.call.invoke.val := congrArg Fin.val sameInvoke
  have p : a.2.port = b.2.port :=
    Action.BeginsCall.port_unique aLive.begins (sameStart.symm ▸ bLive.begins)
  exact different (tr.reply_index_unique aLive (p.symm ▸ (sameStart.symm ▸ bLive))
    a.2.returns (p.symm ▸ b.2.returns))

private theorem Trace.effects_cover_responses {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    ∀ r key out, tr.visible init r = some (.respond key out) →
      ∃ call ∈ (tr.effects init).map ReplyEffect.call, call.reply = some r := by
  intro r key out label
  obtain ⟨e, listed, equal⟩ := tr.effects_at_every_reply init (tr.completed_effect init r label)
  exact ⟨e.call, List.mem_map.mpr ⟨e, listed, rfl⟩, e.2.reply.trans (congrArg some equal)⟩

theorem Trace.effects_select_history {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    Selection (tr.observedHistory init) ((tr.effects init).map (fun e => e.call.toPlaced.1)) := by
  have distinct : (((tr.effects init).map ReplyEffect.call).map
      FourTagSnapshot.TimedHistory.PhysicalCall.invoke).Nodup := by
    rw [List.map_map]
    exact tr.unique_effect_invocations init
  have selected := FourTagSnapshot.TimedHistory.selection_from_physical_calls
    (tr.observedHistory_well_formed init) ((tr.effects init).map ReplyEffect.call) distinct
    (tr.effects_cover_responses init)
  simpa only [List.map_map, Function.comp_def] using selected



private theorem Trace.effects_placement {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    Placement ((tr.effects init).map (fun e => e.call.toPlaced)) := by
  refine ⟨?_, List.pairwise_map.mpr ?_⟩
  · intro point listed
    obtain ⟨effect, _, rfl⟩ := List.mem_map.mp listed
    exact effect.call.toPlaced_valid.2
  · apply (tr.effects_order init).imp
    intro a b ordered
    apply FourTagSnapshot.TimedHistory.cut_mono
    rw [a.cut_eq_slot_div, b.cut_eq_slot_div]
    exact Nat.div_le_div_right ordered


private def Trace.slotState {n m : Nat} {Val : Type} (tr : Trace n m Val) (slot : Nat) : WriterId n → Val :=
  (tr.state (slot / 2)).values

private def Trace.WritesAtSlot {n m : Nat} {Val : Type} (tr : Trace n m Val) (slot : Nat) : Prop :=
  ∃ (r : Fin tr.length) (w : WriterId n), slot = 2 * r.val + 1 ∧ tr.action r.val = .publish w

private theorem Trace.slot_stutters {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {slot : Nat} (bound : slot < 2 * tr.length) (silent : ¬ tr.WritesAtSlot slot) :
    tr.slotState slot = tr.slotState (slot + 1) := by
  by_cases even : slot % 2 = 0
  · have same : (slot + 1) / 2 = slot / 2 := by omega
    simp [Trace.slotState, same]
  · let t := slot / 2
    have time : slot = 2 * t + 1 := by dsimp [t]; omega
    have next : (slot + 1) / 2 = t + 1 := by omega
    have available : t < tr.length := by omega
    unfold Trace.slotState
    rw [next]
    change (tr.state t).values = (tr.state (t + 1)).values
    funext w
    have notWrite : tr.action t ≠ .publish w := fun writes => silent ⟨⟨t, available⟩, w, time, writes⟩
    exact congrArg PubReg.value ((tr.valid t available).pub_eq_of_ne_publish notWrite).symm

private theorem Trace.slots_stutter {n m : Nat} {Val : Type} (tr : Trace n m Val)
    {start finish : Nat} (ordered : start ≤ finish) (bound : finish ≤ 2 * tr.length)
    (silent : ∀ k, start ≤ k → k < finish → ¬ tr.WritesAtSlot k) :
    tr.slotState start = tr.slotState finish := by
  induction finish with
  | zero => rw [show start = 0 by omega]
  | succ t ih =>
    by_cases same : start = t + 1
    · rw [same]
    have earlier := ih (by omega) (by omega) (fun k lo hi => silent k lo (by omega))
    exact earlier.trans (tr.slot_stutters (by omega) (silent t (by omega) (Nat.lt_succ_self _)))

private def ReplyEffect.nextSlot {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {init : tr.Initialized} (e : ReplyEffect init) : Nat :=
  e.slot + e.slot % 2

private theorem ReplyEffect.slot_bound {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {init : tr.Initialized} (e : ReplyEffect init) : e.slot < 2 * tr.length := by
  have replyValid := e.call.observedReply
  rw [e.2.reply] at replyValid
  have cutBound : e.call.effectCut ≤ e.1.val := replyValid.1
  have response := e.1.isLt
  rw [e.cut_eq_slot_div] at cutBound
  omega

private theorem ReplyEffect.odd_is_response {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {init : tr.Initialized} (e : ReplyEffect init) (odd : e.slot % 2 = 1) :
    e.slot = 2 * e.1.val + 1 := by
  rcases e.2.execution with ⟨reads, _⟩ | ⟨w, value, cut, write, arg, _, _⟩
  · simp [ReplyEffect.slot, reads] at odd
  · simp [ReplyEffect.slot, arg, cut]

private theorem ReplyEffect.actual_step {n m : Nat} {Val : Type} {tr : Trace n m Val}
    {init : tr.Initialized} (e : ReplyEffect init) :
    FourTagSnapshot.seqStep (tr.slotState e.slot) e.call.input e.call.output (tr.slotState e.nextSlot) := by
  rcases e.2.execution with ⟨reads, result⟩ | ⟨w, value, cut, write, arg, result, changes⟩
  · have same : e.nextSlot = e.slot := by simp [ReplyEffect.nextSlot, ReplyEffect.slot, reads]
    rw [same]
    have start : tr.slotState e.slot = (tr.state e.call.effectCut).values := by
      unfold Trace.slotState
      rw [← e.cut_eq_slot_div]
    rw [reads, result, start]
    exact ⟨rfl, rfl⟩
  · have pos : e.slot = 2 * e.1.val + 1 := by simp [ReplyEffect.slot, arg, cut]
    have lo : e.slot / 2 = e.1.val := by omega
    have hi : e.nextSlot / 2 = e.1.val + 1 := by
      unfold ReplyEffect.nextSlot
      omega
    unfold Trace.slotState
    rw [lo, hi, arg, result]
    exact changes

private theorem Trace.effects_cover_writes {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (slot : Nat) (writes : tr.WritesAtSlot slot) :
    ∃ e ∈ tr.effects init, e.slot = slot := by
  obtain ⟨r, w, position, wrote⟩ := writes
  obtain ⟨e, listed, same⟩ := tr.effects_at_every_reply init (tr.update_effect init r wrote)
  have physical : tr.action e.1.val = .publish w := by rw [same]; exact wrote
  have noScan : e.call.input ≠ .scan := by
    intro arg
    have onlyWriter {p : Port n m} (ends : (Action.publish (Val := Val) w).EndsCall p) : p = .inl w := by
      cases ends
      rfl
    have endLabel := e.2.returns
    rw [physical] at endLabel
    have workerPort := onlyWriter endLabel
    have begins := e.2.live.begins
    rw [workerPort] at begins
    have neverScan {a : Action n m Val} {s : State n m Val} {p' : Port n m}
        (begins : a.BeginsCall (.inl w)) : a.boundary s ≠ some (p', .inl .scan) := by
      cases begins
      simp [Action.boundary]
    obtain ⟨q, actual, _⟩ := tr.visible_begin_origin init e.call.observedInvoke
    rw [arg] at actual
    exact neverScan begins actual
  have modOdd : e.slot % 2 = 1 := by
    unfold ReplyEffect.slot
    cases h : e.call.input
    · simp
    · exact (noScan h).elim
  exact ⟨e, listed, (e.odd_is_response modOdd).trans (congrArg (fun k : Fin tr.length => 2 * k.val + 1) same |>.trans position.symm)⟩


private theorem Trace.replay_slots {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (effects : List (ReplyEffect init))
    (ordered : effects.Pairwise (fun a b => a.slot ≤ b.slot))
    (distinct : effects.Pairwise (fun a b => a.1 ≠ b.1))
    (floor : Nat)
    (lower : ∀ e ∈ effects, floor ≤ e.slot)
    (coverage : ∀ slot, floor ≤ slot → tr.WritesAtSlot slot → ∃ e ∈ effects, e.slot = slot) :
    Replay FourTagSnapshot.seqStep (tr.slotState floor) (effects.map (fun e => e.call.toPlaced.1)) := by
  induction effects generalizing floor with
  | nil => trivial
  | cons effect rest ih =>
    obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp ordered
    obtain ⟨headDistinct, tailDistinct⟩ := List.pairwise_cons.mp distinct
    have reaches := tr.slots_stutter (lower effect List.mem_cons_self) effect.slot_bound.le (by
      intro slot fromFloor beforeEffect wrote
      obtain ⟨other, listed, same⟩ := coverage slot fromFloor wrote
      rcases List.mem_cons.mp listed with rfl | tail
      · omega
      · have order := headOrder other tail
        omega)
    have noDoubleWrite {other : ReplyEffect init} (member : other ∈ rest)
        (same : other.slot = effect.slot) (odd : effect.slot % 2 = 1) : False := by
      have mark : other.slot % 2 = 1 := same.symm ▸ odd
      have left := effect.odd_is_response odd
      have right := other.odd_is_response mark
      exact headDistinct other member (Fin.ext (by omega) : effect.1 = other.1)
    refine ⟨tr.slotState effect.nextSlot, ?_, ih tailOrder tailDistinct effect.nextSlot ?_ ?_⟩
    · rw [reaches]
      exact effect.actual_step
    · intro other member
      have after := headOrder other member
      unfold ReplyEffect.nextSlot
      by_cases same : other.slot = effect.slot
      · by_cases even : effect.slot % 2 = 0
        · omega
        · exact (noDoubleWrite member same (by omega)).elim
      · omega
    · intro slot newFloor writes
      have original : floor ≤ slot := by
        have minimum := lower effect List.mem_cons_self
        unfold ReplyEffect.nextSlot at newFloor
        omega
      obtain ⟨other, listed, same⟩ := coverage slot original writes
      rcases List.mem_cons.mp listed with equal | tail
      · subst other
        obtain ⟨r, w, writePosition, _⟩ := writes
        unfold ReplyEffect.nextSlot at newFloor
        omega
      · exact ⟨other, tail, same⟩

/-- Every initialized finite execution of the bounded protocol admits a
joint linearization of its actual observable calls and replies. -/
theorem Trace.finite_interval_witness {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    ∃ points : List (Placed (tr.observedHistory init)),
      IntervalWitness FourTagSnapshot.seqStep (tr.state 0).values (tr.observedHistory init) points := by
  refine ⟨(tr.effects init).map (fun e => e.call.toPlaced), ?_, ?_, tr.effects_placement init⟩
  · simpa only [List.map_map, Function.comp_def] using tr.effects_select_history init
  · change Replay _ (tr.slotState 0) _
    rw [List.map_map]
    exact tr.replay_slots init (tr.effects init) (tr.effects_order init) (tr.distinct_replies init)
      0 (fun _ _ => Nat.zero_le _) (fun slot _ writes => tr.effects_cover_writes init slot writes)

/-- The protocol's concrete finite visible history satisfies the sequential
atomic snapshot specification and respects real-time order. -/
theorem Trace.finite_linearizable {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) :
    ∃ ops : List (Chosen (tr.observedHistory init)),
      Linearization FourTagSnapshot.seqStep (tr.state 0).values (tr.observedHistory init) ops := by
  obtain ⟨points, witness⟩ := tr.finite_interval_witness init
  exact ⟨points.map Prod.fst, AtomicHistory.interval_sound witness⟩


open scoped BigOperators

private def ArmSlot.remaining : ArmSlot → Nat
  | .pending => 2
  | .sampled _ => 1
  | .armed _ => 0

private def missing {α : Type} : Option α → Nat
  | none => 1
  | some _ => 0

private def unmarked (b : Bool) : Nat := if b then 0 else 1

private def remainingRetries {n : Nat} (marked : WriterId n → Bool) : Nat :=
  ∑ w, unmarked (marked w)

private def attemptBudget (localCost n : Nat) : Nat := 4 * n + 3 * localCost

private def scanBudget (localCost n : Nat) : Nat := (n + 1) * attemptBudget localCost n

/-- With local cost one this counts all scan instructions. With local cost
zero it counts only primitive register accesses. -/
private def ScanPhase.credit {n m : Nat} {Val : Type} (localCost : Nat) : ScanPhase n m Val → Nat
  | .idle | .finished _ => 0
  | .arming marked slots => remainingRetries marked * attemptBudget localCost n +
      (∑ w, (slots w).remaining) + 2 * n + 3 * localCost
  | .collect1 marked _ first => remainingRetries marked * attemptBudget localCost n +
      (∑ w, missing (first w)) + n + 2 * localCost
  | .collect2 marked _ _ second => remainingRetries marked * attemptBudget localCost n +
      (∑ w, missing (second w)) + localCost

private def Action.scanBaseCost {n m : Nat} {Val : Type} (localCost : Nat) : Action n m Val → Nat
  | .scanArmRead .. | .scanArmWrite .. | .scanCollect1 .. | .scanCollect2 .. => 1
  | .scanBeginCollect1 .. | .scanBeginCollect2 .. | .scanDecideClean ..
  | .scanDecideBorrow .. | .scanDecideRetry .. => localCost
  | _ => 0

private def Action.scanCost {n m : Nat} {Val : Type} (a : Action n m Val)
    (localCost : Nat) (p : Port n m) : Nat :=
  if a.scanOwner = some p then a.scanBaseCost localCost else 0

private theorem sum_updateAt {I A : Type} [Fintype I] [DecidableEq I]
    (f : I → A) (measure : A → Nat) (i : I) (new : A) :
    (∑ j, measure (updateAt f i new j)) + measure (f i) =
      (∑ j, measure (f j)) + measure new := by
  have off : (∑ j ∈ Finset.univ.erase i, measure (updateAt f i new j)) =
      ∑ j ∈ Finset.univ.erase i, measure (f j) := by
    apply Finset.sum_congr rfl
    intro j member
    rw [updateAt_ne _ _ _ _ (Finset.mem_erase.mp member).1]
  have left := Finset.sum_erase_add Finset.univ (fun j => measure (updateAt f i new j)) (Finset.mem_univ i)
  have right := Finset.sum_erase_add Finset.univ (fun j => measure (f j)) (Finset.mem_univ i)
  rw [off, updateAt_self] at left
  omega

private theorem retries_strictly_decrease {n : Nat} {marked next : WriterId n → Bool}
    (keep : ∀ w, marked w = true → next w = true)
    (added : ∃ w, marked w = false ∧ next w = true) :
    remainingRetries next + 1 ≤ remainingRetries marked := by
  apply Nat.succ_le_of_lt
  apply Finset.sum_lt_sum
  · intro w _
    cases old : marked w with
    | false => cases next w <;> simp [unmarked]
    | true => simp [unmarked, keep w old]
  · obtain ⟨w, old, new⟩ := added
    exact ⟨w, Finset.mem_univ _, by simp [unmarked, old, new]⟩

private theorem ScanPhase.initial_credit {n m : Nat} {Val : Type} (localCost : Nat) :
    (ScanPhase.arming (n := n) (m := m) (Val := Val)
      (fun _ => false) (fun _ => .pending)).credit localCost = scanBudget localCost n := by
  simp [ScanPhase.credit, remainingRetries, unmarked, ArmSlot.remaining, scanBudget, attemptBudget,
    Nat.add_mul]
  omega

private theorem ScanEdge.spends_credit {n m : Nat} {Val : Type} {s : State n m Val} {p : Port n m}
    {before after : ScanPhase n m Val} {a : Action n m Val} (edge : ScanEdge p s before a after)
    (localCost : Nat) (notStart : ¬ a.StartsScan p) :
    after.credit localCost + a.scanCost localCost p ≤ before.credit localCost := by
  cases edge with
  | other different => simp [Action.scanCost, different]
  | start begins => exact (notStart begins).elim
  | close closes => cases closes <;> simp [ScanPhase.credit, Action.scanCost, Action.scanBaseCost]
  | @armRead marked slots w pending =>
    have spent := sum_updateAt slots ArmSlot.remaining w (.sampled ((s.pub w).handshake p))
    simp only [pending, show ArmSlot.pending.remaining = 2 from rfl, show (ArmSlot.sampled _).remaining = 1 from rfl] at spent
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost]
    omega
  | @armWrite marked slots w bit sampled =>
    have spent := sum_updateAt slots ArmSlot.remaining w (.armed bit)
    simp only [sampled, show (ArmSlot.sampled bit).remaining = 1 from rfl, show (ArmSlot.armed bit).remaining = 0 from rfl] at spent
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost]
    omega
  | @beginFirst marked slots armed ready =>
    have spent : (∑ w, (slots w).remaining) = 0 := by simp [ready, ArmSlot.remaining]
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost, spent, missing]
    omega
  | @readFirst marked armed first w pending =>
    have spent := sum_updateAt first missing w (some (s.pub w))
    simp only [pending, show missing (none : Option (PubReg n m Val)) = 1 from rfl, show missing (some (s.pub w)) = 0 from rfl] at spent
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost]
    omega
  | @beginSecond marked armed first full ready =>
    have spent : (∑ w, missing (first w)) = 0 := by simp [ready, missing]
    simp only [ScanPhase.credit, spent]
    simp [Action.scanCost, Action.scanOwner, Action.scanBaseCost, missing]
    omega
  | @readSecond marked armed first second w pending =>
    have spent := sum_updateAt second missing w (some (s.pub w))
    simp only [pending, show missing (none : Option (PubReg n m Val)) = 1 from rfl, show missing (some (s.pub w)) = 0 from rfl] at spent
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost]
    omega
  | clean ready decision | borrow ready decision =>
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost]
  | @retry marked armed first second full next ready decision =>
    have exhausted : (∑ w, missing (second w)) = 0 := by simp [ready, missing]
    have decrease := retries_strictly_decrease (decideAttempt_retry decision).2.1 (decideAttempt_retry decision).2.2
    have creditDecrease := Nat.mul_le_mul_right (attemptBudget localCost n) decrease
    rw [Nat.add_mul, Nat.one_mul] at creditDecrease
    simp [ScanPhase.credit, Action.scanCost, Action.scanOwner, Action.scanBaseCost, exhausted, ArmSlot.remaining]
    unfold attemptBudget at *
    omega


private def WriterPhase.reserve {n m : Nat} {Val : Type} (localCost : Nat) : WriterPhase n m Val → Nat
  | .idle => 0
  | .sampling _ saved => (∑ p, missing (saved p)) + scanBudget localCost n + localCost + 1
  | .scanning .. => 1

private def ScanPhase.replyReserve {n m : Nat} {Val : Type} (localCost : Nat) : ScanPhase n m Val → Nat
  | .idle => 0
  | _ => localCost

private def State.credit {n m : Nat} {Val : Type} (s : State n m Val)
    (localCost : Nat) (p : Port n m) : Nat :=
  (s.scanners p).credit localCost +
    match p with
    | .inl w => (s.writers w).reserve localCost
    | .inr q => (s.scanners (.inr q)).replyReserve localCost

private def Action.boundaryCost {n m : Nat} {Val : Type} (localCost : Nat) (p : Port n m) :
    Action n m Val → Nat
  | .sampleProbe w _ | .publish w => if p = .inl w then 1 else 0
  | .startEmbeddedScan w => if p = .inl w then localCost else 0
  | .completeExternalScan q => if p = .inr q then localCost else 0
  | _ => 0

/-- Physical actions charged to a particular operation. With local cost
zero the charge is primitive accesses, and with local cost one it is own
instructions including enabled local decisions and replies. -/
def Action.operationCost {n m : Nat} {Val : Type} (a : Action n m Val) (localCost : Nat) (p : Port n m) : Nat :=
  a.scanCost localCost p + a.boundaryCost localCost p

/-- An update first samples every reader's probe and publishes once; an
external scan adds only its reply to the scanner's own instructions. -/
def operationBudget {n m : Nat} (localCost : Nat) : Port n m → Nat
  | .inl _ => (n + m) + scanBudget localCost n + localCost + 1
  | .inr _ => scanBudget localCost n + localCost

private theorem Step.initial_operation_credit {n m : Nat} {Val : Type} {s t : State n m Val}
    {a : Action n m Val} {p : Port n m} (step : Step s a t) (begins : a.BeginsCall p) (cost : Nat) :
    t.credit cost p = operationBudget cost p := by
  cases begins with
  | update w v =>
    cases step with
    | startUpdate _ _ _ idle =>
      simp [State.credit, operationBudget, idle, WriterPhase.reserve, ScanPhase.credit, missing, Port]
  | scan q =>
    cases step with
    | startExternalScan _ _ =>
      simp [State.credit, operationBudget, ScanPhase.initial_credit, ScanPhase.replyReserve]

private theorem Step.external_spends_credit {n m : Nat} {Val : Type} {s t : State n m Val}
    {a : Action n m Val} (step : Step s a t) (q : ExtScannerId m) (cost : Nat)
    (busy : s.busy (.inr q) = true) :
    t.credit cost (.inr q) + a.operationCost cost (.inr q) ≤ s.credit cost (.inr q) := by
  have edge := step.at_scan_port (.inr q)
  change (s.scanners (.inr q)).busy = true at busy
  unfold State.credit Action.operationCost
  dsimp only
  generalize old : s.scanners (.inr q) = before at busy edge ⊢
  generalize new : t.scanners (.inr q) = after at edge ⊢
  have moves (quiet : ¬ a.StartsScan (.inr q)) := edge.spends_credit cost quiet
  have extras (other : a.scanOwner ≠ some (.inr q)) : a.boundaryCost cost (.inr q) = 0 := by
    cases a with
    | completeExternalScan e =>
      have notOwn : q ≠ e := fun h => other (by rw [h]; rfl)
      simp [Action.boundaryCost, notOwn]
    | _ => simp [Action.boundaryCost]
  cases edge with
  | other different => simp [Action.scanCost, different, extras different]
  | start starts => simp [ScanPhase.busy] at busy
  | close closes =>
    cases closes
    simp [ScanPhase.credit, ScanPhase.replyReserve, Action.scanCost, Action.scanOwner,
      Action.scanBaseCost, Action.boundaryCost]
  | _ =>
    have part := moves (by intro h; cases h)
    simp [ScanPhase.replyReserve, Action.boundaryCost]
    omega

private theorem Step.writer_spends_credit {n m : Nat} {Val : Type} {s t : State n m Val}
    {a : Action n m Val} (step : Step s a t) (w : WriterId n) (cost : Nat)
    (busy : s.busy (.inl w) = true) :
    t.credit cost (.inl w) + a.operationCost cost (.inl w) ≤ s.credit cost (.inl w) := by
  have scanning (quiet : ¬ a.StartsScan (.inl w)) :=
    (step.at_scan_port (.inl w)).spends_credit cost quiet
  have unchanged (same : t.writers w = s.writers w)
      (quiet : ¬ a.StartsScan (.inl w)) (other : a.boundaryCost cost (.inl w) = 0) :
      t.credit cost (.inl w) + a.operationCost cost (.inl w) ≤ s.credit cost (.inl w) := by
    have moves := scanning quiet
    simp [State.credit, Action.operationCost, same, other]
    omega
  cases step with
  | startUpdate k value idle localIdle =>
    by_cases same : w = k
    · subst w
      simp [State.busy, idle, WriterPhase.input?] at busy
    · exact unchanged (by simp [same]) (by intro h; cases h) rfl
  | sampleProbe k p value sampled phase pending =>
    by_cases same : w = k
    · subst w
      have spent := sum_updateAt sampled missing p (some (!(s.probes p k)))
      change _ + missing (sampled p) = _ + missing (some (!(s.probes p k))) at spent
      rw [pending] at spent
      have one : missing (none : Option Bool) = 1 := rfl
      have zero : missing (some (!(s.probes p k))) = 0 := rfl
      rw [one, zero] at spent
      simp [State.credit, phase, WriterPhase.reserve, Action.operationCost, Action.scanCost,
        Action.scanOwner, Action.boundaryCost]
      omega
    · exact unchanged (by simp [same]) (by intro h; cases h) (by simp [Action.boundaryCost, same])
  | startEmbeddedScan k value sampled echo phase ready idle =>
    by_cases same : w = k
    · subst w
      have full : (∑ p, missing (sampled p)) = 0 := by simp [ready, missing]
      simp [State.credit, phase, WriterPhase.reserve, Action.operationCost, Action.scanCost,
        Action.scanOwner, Action.scanBaseCost, Action.boundaryCost, ScanPhase.initial_credit,
        idle, full]
      simp only [ScanPhase.credit]
      omega
    · exact unchanged (by simp [same]) (by intro h; cases h; exact same rfl) (by simp [Action.boundaryCost, same])
  | publish k value echo view phase finished =>
    by_cases same : w = k
    · subst w
      simp [State.credit, phase, WriterPhase.reserve, Action.operationCost, Action.scanCost,
        Action.scanOwner, Action.scanBaseCost, Action.boundaryCost, ScanPhase.credit, finished]
    · exact unchanged (by simp [same]) (by intro h; cases h) (by simp [Action.boundaryCost, same])
  | _ => exact unchanged rfl (by intro h; cases h) (by simp [Action.boundaryCost])

private theorem Step.spends_operation_credit {n m : Nat} {Val : Type} {s t : State n m Val}
    {a : Action n m Val} (step : Step s a t) (p : Port n m) (cost : Nat)
    (busy : s.busy p = true) :
    t.credit cost p + a.operationCost cost p ≤ s.credit cost p := by
  cases p with
  | inl w => exact step.writer_spends_credit w cost busy
  | inr q => exact step.external_spends_credit q cost busy

private theorem State.positive_busy_credit {n m : Nat} {Val : Type} {s : State n m Val} {p : Port n m}
    (busy : s.busy p = true) : 0 < s.credit 1 p := by
  cases p with
  | inl w => cases phase : s.writers w <;> simp [State.busy, State.credit, phase, WriterPhase.input?,
      WriterPhase.reserve] at busy ⊢
  | inr q => cases phase : s.scanners (.inr q) <;> simp [State.busy, State.credit, phase, ScanPhase.busy,
      ScanPhase.replyReserve] at busy ⊢


/-- Sum actual charges on a physical trace interval. -/
def Trace.operationCharges {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (cost : Nat) (port : Port n m) (start : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => tr.operationCharges cost port start d + (tr.action (start + d)).operationCost cost port

private theorem Trace.running_operation_credit {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (port : Port n m) (cost : Nat) {call : Nat} (present : call < tr.length)
    (begins : (tr.action call).BeginsCall port)
    (d : Nat) (within : call + 1 + d ≤ tr.length)
    (active : ∀ i, call < i → i < call + 1 + d → (tr.state i).busy port = true) :
    tr.operationCharges cost port (call + 1) d + (tr.state (call + 1 + d)).credit cost port ≤
      operationBudget cost port := by
  induction d with
  | zero =>
    have credit := (tr.valid call present).initial_operation_credit begins cost
    simpa only [Trace.operationCharges, Nat.add_zero, Nat.zero_add] using credit.le
  | succ d ih =>
    have previous := ih (by omega) (fun i lo hi => active i lo (by omega))
    have step := tr.valid (call + 1 + d) (by omega)
    have spends := step.spends_operation_credit port cost (active (call + 1 + d) (by omega) (by omega))
    change tr.operationCharges cost port (call + 1) d +
        (tr.action (call + 1 + d)).operationCost cost port +
        (tr.state (call + 1 + d + 1)).credit cost port ≤ operationBudget cost port
    omega

/-- Charge the actual instructions from just after an invocation through
its own reply. Set the local cost to zero to count only register accesses. -/
theorem Trace.completed_operation_budget {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (init : tr.Initialized) (port : Port n m) (cost : Nat) (r : Fin tr.length)
    (ends : (tr.action r.val).EndsCall port) :
    let call := tr.responseStart init r ends
    tr.operationCharges cost port (call + 1) (r.val - call) ≤ operationBudget cost port := by
  let call := tr.responseStart init r ends
  have active := tr.responseStart_window init r ends
  have prior : call < r.val := active.before
  have within : call + 1 + (r.val - call) ≤ tr.length := by have := r.isLt; omega
  have costs := tr.running_operation_credit port cost (Nat.lt_trans prior r.isLt) active.begins
    (r.val - call) within (fun i lo hi => active.active i lo (by omega))
  exact Nat.le_trans (Nat.le_add_right _ _) costs

private theorem Trace.busy_until_reply {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (port : Port n m) {call : Nat} (present : call < tr.length)
    (begins : (tr.action call).BeginsCall port) :
    ∀ i, call < i → i ≤ tr.length →
      (∀ r, call < r → r < i → ¬ (tr.action r).EndsCall port) → (tr.state i).busy port = true := by
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro after bound noReply
    by_cases first : i = call
    · subst i
      exact ((tr.valid call present).begin_sets_busy begins).2
    have alive := ih (by omega) (by omega) (fun r lo hi => noReply r lo (by omega))
    cases next : (tr.state (i + 1)).busy port with
    | true => rfl
    | false =>
      have edge := (tr.valid i (by omega)).call_edge port
      rw [alive, next] at edge
      exact (noReply i (by omega) (Nat.lt_succ_self _) edge.returns_when_idle).elim

/-- A pending call cannot consume its entire own-instruction budget
without receiving a reply in that prefix. -/
theorem Trace.reply_within_operation_budget {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (port : Port n m) {call : Nat} (present : call < tr.length) (begins : (tr.action call).BeginsCall port)
    {d : Nat} (within : call + 1 + d ≤ tr.length)
    (spent : operationBudget 1 port ≤ tr.operationCharges 1 port (call + 1) d) :
    ∃ r, call < r ∧ r < call + 1 + d ∧ (tr.action r).EndsCall port := by
  by_contra! missingReply
  have stayed (i : Nat) (lo : call < i) (hi : i ≤ call + 1 + d) : (tr.state i).busy port = true :=
    tr.busy_until_reply port present begins i lo (by omega)
      (fun r after before => missingReply r after (by omega))
  have credit := tr.running_operation_credit port 1 present begins d within
    (fun i lo hi => stayed i lo (by omega))
  have positive := State.positive_busy_credit (stayed (call + 1 + d) (by omega) (Nat.le_refl _))
  omega


private theorem scan_has_instruction {n m : Nat} {Val : Type} {s : State n m Val} (p : Port n m)
    (active : (s.scanners p).busy = true)
    (notFinished : ∀ view, s.scanners p ≠ .finished view) :
    ∃ a t, Step s a t ∧ a.operationCost 1 p = 1 := by
  classical
  cases phase : s.scanners p with
  | idle => simp [ScanPhase.busy, phase] at active
  | finished view => exact (notFinished view phase).elim
  | arming marked slots =>
    by_cases allArmed : ∀ w, ∃ b, slots w = .armed b
    · choose armed complete using allArmed
      exact ⟨_, _, .scanBeginCollect1 p marked slots armed phase complete,
        by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
    · obtain ⟨w, more⟩ := not_forall.mp allArmed
      cases found : slots w with
      | pending =>
        exact ⟨_, _, .scanArmRead p w marked slots phase found,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | sampled bit =>
        exact ⟨_, _, .scanArmWrite p w marked slots bit phase found,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | armed bit => exact (more ⟨bit, found⟩).elim
  | collect1 marked armed first =>
    by_cases complete : ∀ w, ∃ v, first w = some v
    · choose full saved using complete
      exact ⟨_, _, .scanBeginCollect2 p marked armed first full phase saved,
        by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
    · obtain ⟨w, more⟩ := not_forall.mp complete
      cases found : first w with
      | none =>
        exact ⟨_, _, .scanCollect1 p w marked armed first phase found,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | some record => exact (more ⟨record, found⟩).elim
  | collect2 marked armed first second =>
    by_cases complete : ∀ w, ∃ v, second w = some v
    · choose full saved using complete
      cases decision : decideAttempt p marked armed first full with
      | clean view =>
        exact ⟨_, _, .scanDecideClean p marked armed first second full view phase saved decision,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | borrow donor view =>
        exact ⟨_, _, .scanDecideBorrow p donor marked armed first second full view phase saved decision,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | retry marked' =>
        exact ⟨_, _, .scanDecideRetry p marked armed first second full marked' phase saved decision,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
    · obtain ⟨w, more⟩ := not_forall.mp complete
      cases found : second w with
      | none =>
        exact ⟨_, _, .scanCollect2 p w marked armed first second phase found,
          by simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      | some record => exact (more ⟨record, found⟩).elim

private def WriterPhase.insideScan {n m : Nat} {Val : Type} : WriterPhase n m Val → Bool
  | .scanning .. => true
  | _ => false

private def State.pairedPhase {n m : Nat} {Val : Type} (s : State n m Val) : Prop :=
  ∀ w, (s.scanners (.inl w)).busy = (s.writers w).insideScan

private theorem ScanEdge.embedded_busy_same {n m : Nat} {Val : Type} {s : State n m Val}
    {w : WriterId n} {before after : ScanPhase n m Val} {a : Action n m Val}
    (edge : ScanEdge (.inl w) s before a after)
    (notStart : a ≠ .startEmbeddedScan w) (notWrite : a ≠ .publish w) :
    after.busy = before.busy := by
  cases edge with
  | start opened => cases opened; exact (notStart rfl).elim
  | close closed => cases closed; exact (notWrite rfl).elim
  | _ => rfl

private theorem Step.paired_phase_preserved {n m : Nat} {Val : Type}
    {s t : State n m Val} {a : Action n m Val} (step : Step s a t) (paired : s.pairedPhase) :
    t.pairedPhase := by
  intro w
  have scans (q : a ≠ .startEmbeddedScan w) (r : a ≠ .publish w) :=
    (step.at_scan_port (.inl w)).embedded_busy_same q r
  have unchanged (writers : t.writers w = s.writers w)
      (q : a ≠ .startEmbeddedScan w) (r : a ≠ .publish w) :
      (t.scanners (.inl w)).busy = (t.writers w).insideScan := by
    rw [scans q r, writers, paired w]
  cases step with
  | startUpdate k value phase ready =>
    by_cases same : w = k
    · subst w
      simp [ready, ScanPhase.busy, WriterPhase.insideScan]
    · exact unchanged (by simp [same]) (by intro h; cases h) (by intro h; cases h)
  | sampleProbe k p value old phase next =>
    by_cases same : w = k
    · subst w
      simpa [phase, WriterPhase.insideScan] using paired k
    · exact unchanged (by simp [same]) (by intro h; cases h) (by intro h; cases h)
  | startEmbeddedScan k value saved echo phase ready idle =>
    by_cases same : w = k
    · subst w
      simp [WriterPhase.insideScan, ScanPhase.busy]
    · exact unchanged (by simp [same]) (fun h => same (Action.startEmbeddedScan.inj h).symm)
        (by intro h; cases h)
  | publish k value echo view phase ready =>
    by_cases same : w = k
    · subst w
      simp [WriterPhase.insideScan, ScanPhase.busy]
    · exact unchanged (by simp [same]) (by intro h; cases h) (fun h => same (Action.publish.inj h).symm)
  | _ => exact unchanged rfl (by intro h; cases h) (by intro h; cases h)

private theorem Trace.paired_phase {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (initialized : tr.Initialized) : ∀ t ≤ tr.length, (tr.state t).pairedPhase := by
  intro t
  induction t with
  | zero =>
    intro _ w
    obtain ⟨values, starts⟩ := initialized
    rw [starts]
    rfl
  | succ t ih =>
    intro within
    exact (tr.valid t (by omega)).paired_phase_preserved (ih (by omega))

/-- Any pending bounded snapshot operation has a next own instruction. -/
theorem Trace.operation_instruction_enabled {n m : Nat} {Val : Type} (tr : Trace n m Val)
    (initialized : tr.Initialized) (p : Port n m) {i : Nat} (bound : i ≤ tr.length)
    (pending : (tr.state i).busy p = true) :
    ∃ a t, Step (tr.state i) a t ∧ a.operationCost 1 p = 1 := by
  classical
  let s := tr.state i
  have paired := tr.paired_phase initialized i bound
  change s.pairedPhase at paired
  change s.busy p = true at pending
  cases p with
  | inr q =>
    by_cases finished : ∃ view, s.scanners (.inr q) = .finished view
    · obtain ⟨view, found⟩ := finished
      exact ⟨_, _, .completeExternalScan q view found, by
        simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
    · exact scan_has_instruction (.inr q) pending (by simpa only [not_exists] using finished)
  | inl w =>
    cases phase : s.writers w with
    | idle => simp [State.busy, WriterPhase.input?, phase] at pending
    | sampling value saved =>
      by_cases allSampled : ∀ p, ∃ bit, saved p = some bit
      · choose echo complete using allSampled
        have quiet : s.scanners (.inl w) = .idle := by
          have link := paired w
          cases active : s.scanners (.inl w) <;> simp_all [WriterPhase.insideScan, ScanPhase.busy]
        exact ⟨_, _, .startEmbeddedScan w value saved echo phase complete quiet, by
          simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      · obtain ⟨p, more⟩ := not_forall.mp allSampled
        cases found : saved p with
        | none =>
          exact ⟨_, _, .sampleProbe w p value saved phase found, by
            simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.boundaryCost]⟩
        | some bit => exact (more ⟨bit, found⟩).elim
    | scanning value echo =>
      by_cases finished : ∃ view, s.scanners (.inl w) = .finished view
      · obtain ⟨view, done⟩ := finished
        exact ⟨_, _, .publish w value echo view phase done, by
          simp [Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost, Action.boundaryCost]⟩
      · have active : (s.scanners (.inl w)).busy = true := by simpa [phase, WriterPhase.insideScan] using paired w
        exact scan_has_instruction (.inl w) active (by simpa only [not_exists] using finished)


/-- An infinite sequence of actual physical transitions. -/
structure InfiniteTrace (n m : Nat) (Val : Type) where
  state : Nat → State n m Val
  action : Nat → Action n m Val
  valid : ∀ t, Step (state t) (action t) (state (t + 1))

def InfiniteTrace.prefix {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val) (len : Nat) : Trace n m Val :=
  ⟨len, tr.state, tr.action, fun i _ => tr.valid i⟩

/-- Weak fairness of own instructions, required only while a call remains
continuously busy. A port may remain idle after completing a call. -/
def InfiniteTrace.WeaklyFairPort {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val) (p : Port n m) : Prop :=
  ∀ i, (∀ j, i ≤ j → (tr.state j).busy p = true) →
    ∃ j, i ≤ j ∧ (tr.action j).operationCost 1 p = 1

private theorem InfiniteTrace.prefix_charge_same {n m : Nat} {Val : Type}
    (tr : InfiniteTrace n m Val) (p : Port n m) (length length' cost start d : Nat) :
    (tr.prefix length).operationCharges cost p start d = (tr.prefix length').operationCharges cost p start d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [Trace.operationCharges, ih]
    rfl

/-- Under weak fairness, a bounded snapshot call receives its own reply.
The conclusion singles out the first reply after the invocation. -/
theorem InfiniteTrace.wait_free {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (p : Port n m) {call : Nat} (begins : (tr.action call).BeginsCall p)
    (fair : tr.WeaklyFairPort p) :
    ∃ r, call < r ∧ (tr.action r).EndsCall p ∧
      ∀ i, call < i → i < r → ¬ (tr.action i).EndsCall p := by
  have completes : ∃ r, call < r ∧ (tr.action r).EndsCall p := by
    by_contra! noReply
    have alwaysBusy (i : Nat) (after : call < i) : (tr.state i).busy p = true :=
      (tr.prefix i).busy_until_reply p after begins i after (Nat.le_refl _)
        (fun r lo _ => noReply r lo)
    let count := (tr.prefix 0).operationCharges 1 p (call + 1)
    have mono : Monotone count := by
      apply monotone_nat_of_le_succ
      intro d
      exact Nat.le_add_right _ _
    have unboundedCharge : ∀ k, ∃ d, k ≤ count d := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨d, before⟩ := ih
        obtain ⟨j, after, charged⟩ := fair (call + 1 + d) (fun i h => alwaysBusy i (by omega))
        let offset := j - (call + 1)
        have order : d ≤ offset := by dsimp [offset]; omega
        have position : call + 1 + offset = j := by dsimp [offset]; omega
        have progress := mono order
        refine ⟨offset + 1, ?_⟩
        change k + 1 ≤ count offset + (tr.action (call + 1 + offset)).operationCost 1 p
        rw [position, charged]
        omega
    obtain ⟨d, spent⟩ := unboundedCharge (operationBudget 1 p)
    let len := call + 1 + d
    have finiteCharge := tr.prefix_charge_same p 0 len 1 (call + 1) d
    have enough : operationBudget 1 p ≤ (tr.prefix len).operationCharges 1 p (call + 1) d :=
      spent.trans_eq finiteCharge
    have before : call < (tr.prefix len).length := by change call < len; dsimp [len]; omega
    obtain ⟨r, afterCall, _, ends⟩ := (tr.prefix len).reply_within_operation_budget p
      before begins (Nat.le_refl len) enough
    exact noReply r afterCall ends
  classical
  exact ⟨Nat.find completes, (Nat.find_spec completes).1, (Nat.find_spec completes).2,
    fun i later before ends => Nat.find_min completes before ⟨later, ends⟩⟩

theorem operationBudget_scan_accesses {n m : Nat} (q : ExtScannerId m) :
    operationBudget (n := n) 0 (.inr q) = (n + 1) * (4 * n) := by
  simp [operationBudget, scanBudget, attemptBudget]

theorem operationBudget_update_accesses {n m : Nat} (w : WriterId n) :
    operationBudget (m := m) 0 (.inl w) = (n + m) + (n + 1) * (4 * n) + 1 := by
  simp [operationBudget, scanBudget, attemptBudget]

theorem operationBudget_scan_steps {n m : Nat} (q : ExtScannerId m) :
    operationBudget (n := n) 1 (.inr q) = (n + 1) * (4 * n + 3) + 1 := by
  simp [operationBudget, scanBudget, attemptBudget]

theorem operationBudget_update_steps {n m : Nat} (w : WriterId n) :
    operationBudget (m := m) 1 (.inl w) = (n + m) + (n + 1) * (4 * n + 3) + 2 := by
  simp [operationBudget, scanBudget, attemptBudget, Nat.add_assoc]


private def Action.taskPort {n m : Nat} {Val : Type} : Action n m Val → Port n m
  | .startUpdate w _ | .sampleProbe w _ | .startEmbeddedScan w | .publish w => .inl w
  | .startExternalScan q | .completeExternalScan q => .inr q
  | .scanArmRead p _ | .scanArmWrite p _ | .scanBeginCollect1 p | .scanCollect1 p _
  | .scanBeginCollect2 p | .scanCollect2 p _ | .scanDecideClean p | .scanDecideBorrow p _
  | .scanDecideRetry p => p

private theorem Action.own_instruction_cost {n m : Nat} {Val : Type} {a : Action n m Val}
    (notInvoked : ∀ p, ¬ a.BeginsCall p) : a.operationCost 1 a.taskPort = 1 := by
  cases a with
  | startUpdate w val => exact (notInvoked (.inl w) (.update w val)).elim
  | startExternalScan q => exact (notInvoked (.inr q) (.scan q)).elim
  | _ =>
    simp [Action.taskPort, Action.operationCost, Action.scanCost, Action.scanOwner, Action.scanBaseCost,
      Action.boundaryCost]

private theorem Action.other_instruction_free {n m : Nat} {Val : Type} {a : Action n m Val}
    {p : Port n m} (other : p ≠ a.taskPort) : a.operationCost 1 p = 0 := by
  have reverse : a.taskPort ≠ p := Ne.symm other
  cases a <;> simp_all [Action.taskPort, Action.operationCost, Action.scanCost, Action.scanOwner,
    Action.boundaryCost]

private theorem Step.own_instruction_busy {n m : Nat} {Val : Type} {s t : State n m Val} {a : Action n m Val}
    (step : Step s a t) (paired : s.pairedPhase)
    (notInvoked : ∀ p, ¬ a.BeginsCall p) : s.busy a.taskPort = true := by
  have scanner {p : Port n m} (running : (s.scanners p).busy = true) : s.busy p = true := by
    cases p with
    | inr q => exact running
    | inl w =>
      have equation := paired w
      cases h : s.writers w <;> simp_all [State.busy, WriterPhase.input?, WriterPhase.insideScan]
  cases step with
  | startUpdate w val _ _ => exact (notInvoked (.inl w) (.update w val)).elim
  | startExternalScan q _ => exact (notInvoked (.inr q) (.scan q)).elim
  | sampleProbe _ _ _ _ phase _ | startEmbeddedScan _ _ _ _ phase _ _
  | publish _ _ _ _ phase _ =>
    simp [Action.taskPort, State.busy, WriterPhase.input?, phase]
  | completeExternalScan _ _ phase =>
    simp [Action.taskPort, State.busy, ScanPhase.busy, phase]
  | scanArmRead _ _ _ _ phase _ | scanArmWrite _ _ _ _ _ phase _
  | scanBeginCollect1 _ _ _ _ phase _ | scanCollect1 _ _ _ _ _ phase _
  | scanBeginCollect2 _ _ _ _ _ phase _ | scanCollect2 _ _ _ _ _ _ phase _
  | scanDecideClean _ _ _ _ _ _ _ phase _ _ | scanDecideBorrow _ _ _ _ _ _ _ _ phase _ _
  | scanDecideRetry _ _ _ _ _ _ _ phase _ _ =>
    exact scanner (by simp [Action.taskPort, ScanPhase.busy, phase])

private theorem State.idle_credit_zero {n m : Nat} {Val : Type} {s : State n m Val} {p : Port n m}
    (paired : s.pairedPhase) (idle : s.busy p = false) : s.credit 1 p = 0 := by
  cases p with
  | inr q =>
    cases h : s.scanners (.inr q) <;>
      simp_all [State.busy, ScanPhase.busy, State.credit, ScanPhase.credit, ScanPhase.replyReserve]
  | inl w =>
    have eq := paired w
    cases phase : s.writers w <;> simp [State.busy, WriterPhase.input?, phase] at idle
    have sc : s.scanners (.inl w) = .idle := by
      cases h : s.scanners (.inl w) <;> simp_all [WriterPhase.insideScan, ScanPhase.busy]
    simp [State.credit, sc, phase, ScanPhase.credit, WriterPhase.reserve]

private theorem CallEdge.idle_stays_idle {n m : Nat} {Val : Type} {p : Port n m}
    {a : Action n m Val} {after : Bool} (edge : CallEdge p false a after) (notInvoked : ¬ a.BeginsCall p) :
    after = false := by
  cases edge with
  | same _ _ => rfl
  | enter begins => exact (notInvoked begins).elim

private theorem Step.silent_lowers_total_credit {n m : Nat} {Val : Type}
    {s t : State n m Val} {a : Action n m Val} (step : Step s a t)
    (before : s.pairedPhase) (notInvoked : ∀ p, ¬ a.BeginsCall p) :
    (∑ p : Port n m, t.credit 1 p) < ∑ p : Port n m, s.credit 1 p := by
  have after := step.paired_phase_preserved before
  have actor := step.own_instruction_busy before notInvoked
  have paid := step.spends_operation_credit a.taskPort 1 actor
  rw [Action.own_instruction_cost notInvoked] at paid
  apply Finset.sum_lt_sum
  · intro p _
    cases busy : s.busy p with
    | true =>
      have spends := step.spends_operation_credit p 1 busy
      omega
    | false =>
      have transition := step.call_edge p
      rw [busy] at transition
      have stillIdle := transition.idle_stays_idle (notInvoked p)
      rw [State.idle_credit_zero before busy, State.idle_credit_zero after stillIdle]
  · exact ⟨a.taskPort, Finset.mem_univ _, by omega⟩


def InfiniteTrace.Initialized {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val) : Prop :=
  ∃ values : WriterId n → Val, tr.state 0 = State.init values

private theorem InfiniteTrace.initialized_prefix {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) (length : Nat) : (tr.prefix length).Initialized := initialized

noncomputable def InfiniteTrace.visibleAt {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) (i : Nat) : Option (Event (SnapshotInput Val n) (SnapshotOutput Val n)) :=
  (tr.prefix (i + 1)).visible (tr.initialized_prefix initialized _) ⟨i, Nat.lt_succ_self i⟩

private theorem Trace.visible_silent {n m : Nat} {Val : Type} (tr : Trace n m Val) (init : tr.Initialized)
    {i : Fin tr.length} (silent : (tr.action i.val).boundary (tr.state i.val) = none) :
    tr.visible init i = none := by
  unfold Trace.visible
  split
  · rfl
  · rename_i actual
    rw [silent] at actual
    cases actual
  · rename_i actual
    rw [silent] at actual
    cases actual

/-- Extending a physical prefix preserves every earlier observable event
and the invocation identity used to label its reply. -/
theorem InfiniteTrace.visible_prefix {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) {length : Nat} (i : Fin length) :
    (tr.prefix length).visible (tr.initialized_prefix initialized length) i = tr.visibleAt initialized i.val := by
  let long := tr.prefix length
  let short := tr.prefix (i.val + 1)
  let index : Fin short.length := ⟨i.val, Nat.lt_succ_self i.val⟩
  let longInit := tr.initialized_prefix initialized length
  let shortInit := tr.initialized_prefix initialized (i.val + 1)
  change long.visible longInit i = short.visible shortInit index
  cases label : (tr.action i.val).boundary (tr.state i.val) with
  | none => exact (long.visible_silent longInit label).trans (short.visible_silent shortInit (i := index) label).symm
  | some found =>
    obtain ⟨port, event⟩ := found
    cases event with
    | inl input =>
      exact (long.visible_begin longInit label).trans (short.visible_begin shortInit (i := index) label).symm
    | inr out =>
      have ends : (short.action index.val).EndsCall port := Action.boundary_ends label
      have active := short.responseStart_window shortInit index ends
      have kept : CallWindow long port (short.responseStart shortInit index ends) i.val :=
        ⟨active.before, active.begins, active.active⟩
      exact (long.visible_end longInit label kept).trans (short.visible_end shortInit (r := index) label active).symm

/-- Observable events recur arbitrarily late in every initialized infinite
execution. A silent suffix would spend total remaining work on every step
and could never replenish that work with a new invocation. -/
theorem InfiniteTrace.visible_cofinal {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) (start : Nat) :
    ∃ i, start ≤ i ∧ (tr.visibleAt initialized i).isSome := by
  by_contra! silent
  let total (i : Nat) := ∑ p : Port n m, (tr.state i).credit 1 p
  have drops (i : Nat) (after : start ≤ i) : total (i + 1) < total i := by
    have notInvoked (p : Port n m) (begins : (tr.action i).BeginsCall p) : False := by
      obtain ⟨input, label⟩ := begins.boundary (tr.state i)
      have starts := (tr.prefix (i + 1)).visible_begin (tr.initialized_prefix initialized _)
        (i := ⟨i, Nat.lt_succ_self i⟩) label
      exact silent i after (by change ((tr.prefix (i + 1)).visible _ _).isSome = true; rw [starts]; rfl)
    apply (tr.valid i).silent_lowers_total_credit _ notInvoked
    exact (tr.prefix i).paired_phase (tr.initialized_prefix initialized i) i (Nat.le_refl i)
  have remaining : ∀ d, total (start + d) + d ≤ total start := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have next := drops (start + d) (Nat.le_add_right _ _)
      change total (start + d + 1) + (d + 1) ≤ total start
      omega
  have contradiction := remaining (total start + 1)
  omega


/-- Ignore internal actions while retaining both payloads and call identity. -/
noncomputable def InfiniteTrace.visibleWord {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) : IOA.Word (Event (SnapshotInput Val n) (SnapshotOutput Val n)) :=
  (IOA.Word.ofStream (tr.visibleAt initialized)).filterMap id

private theorem InfiniteTrace.count_visible_prefix {n m : Nat} {Val : Type}
    (tr : InfiniteTrace n m Val) (initialized : tr.Initialized) {length : Nat} (i : Nat)
    (within : i ≤ length) :
    (IOA.Word.ofStream (tr.visibleAt initialized)).count id i =
      FourTagSnapshot.TimedHistory.cut ((tr.prefix length).visible (tr.initialized_prefix initialized length)) i := by
  let vis := (tr.prefix length).visible (tr.initialized_prefix initialized length)
  change (IOA.Word.ofStream (tr.visibleAt initialized)).count id i =
    (IOA.Word.ofList (List.ofFn vis)).count id i
  induction i with
  | zero => rfl
  | succ i ih =>
    have bound : i < length := by omega
    have position : (IOA.Word.ofList (List.ofFn vis)).get? i = some (vis ⟨i, bound⟩) := by
      change (List.ofFn vis)[i]? = _
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact bound)]
      simp
    rw [IOA.Word.count_succ, IOA.Word.count_succ, ih (by omega), position]
    have same : vis ⟨i, bound⟩ = tr.visibleAt initialized i := tr.visible_prefix initialized ⟨i, bound⟩
    rw [same]
    rfl

private theorem InfiniteTrace.observed_event_in_word {n m : Nat} {Val : Type}
    (tr : InfiniteTrace n m Val) (initialized : tr.Initialized) (length : Nat)
    (j : Fin ((tr.prefix length).observedHistory (tr.initialized_prefix initialized length)).length) :
    (tr.visibleWord initialized).get? j.val =
      some (((tr.prefix length).observedHistory (tr.initialized_prefix initialized length)).get j) := by
  obtain ⟨i, rank, observed⟩ := FourTagSnapshot.TimedHistory.event_has_raw_position j
  have raw := tr.visible_prefix initialized i
  have count := tr.count_visible_prefix initialized i.val (Nat.le_of_lt i.isLt)
  unfold InfiniteTrace.visibleWord
  apply (IOA.Word.filterMap_get?_iff ..).mpr
  refine ⟨i.val, count.trans rank, ?_⟩
  exact raw.symm.trans observed

/-- An initialized infinite execution has an infinite observable history.
Its actual packed stream admits a single stream-wide linearization witness. -/
theorem InfiniteTrace.infinite_linearizable {n m : Nat} {Val : Type} (tr : InfiniteTrace n m Val)
    (initialized : tr.Initialized) :
    ∃ events : Nat → Event (SnapshotInput Val n) (SnapshotOutput Val n),
      tr.visibleWord initialized = IOA.Word.ofStream events ∧
      Nonempty (InfiniteIntervalWitness FourTagSnapshot.sequentialSnapshot (tr.state 0).values events) := by
  let physical := IOA.Word.ofStream (tr.visibleAt initialized)
  obtain ⟨events, packed⟩ := IOA.Word.filterMap_infinite_of_cofinal physical id (tr.visible_cofinal initialized)
  refine ⟨events, packed, ?_⟩
  apply infiniteIntervalWitness_of_prefixes
  intro n
  have existsEvent : (physical.filterMap id).get? n = some (events n) := by rw [packed]; rfl
  obtain ⟨i, atIndex, hit⟩ := (IOA.Word.filterMap_get?_iff ..).mp existsEvent
  let run := tr.prefix (i + 1)
  let starts := tr.initialized_prefix initialized (i + 1)
  let h := run.observedHistory starts
  have real : run.visible starts ⟨i, Nat.lt_succ_self i⟩ = some (events n) :=
    (tr.visible_prefix initialized ⟨i, Nat.lt_succ_self i⟩).trans hit
  obtain ⟨j, atCut, _⟩ := FourTagSnapshot.TimedHistory.emitted_at_cut real
  have count := tr.count_visible_prefix initialized i (Nat.le_succ i)
  have jIndex : j.val = n := atCut.trans (count.symm.trans atIndex)
  have size : n ≤ h.length := by
    have present : j.val < h.length := j.isLt
    omega
  have same : h.take n = streamPrefix events n := by
    apply List.ext_get
    · simp [List.length_take, Nat.min_eq_left size, streamPrefix]
    · intro t left right
      have within : t < h.length := by
        rw [List.length_take] at left
        exact Nat.lt_of_lt_of_le left (Nat.min_le_right n h.length)
      have event := tr.observed_event_in_word initialized (i + 1) ⟨t, within⟩
      change (physical.filterMap id).get? t = some (h.get ⟨t, within⟩) at event
      rw [packed] at event
      have label : events t = h.get ⟨t, within⟩ := Option.some.inj event
      simpa [streamPrefix, List.get_eq_getElem] using label.symm
  obtain ⟨points, witness⟩ := run.finite_interval_witness starts
  obtain ⟨limited, follows⟩ := intervalWitness_take witness n
  rw [← same]
  exact ⟨limited, FourTagSnapshot.seqStep_is_deterministic ▸ follows⟩

end DistributedAlgorithms.SharedMemory.BoundedSnapshot
