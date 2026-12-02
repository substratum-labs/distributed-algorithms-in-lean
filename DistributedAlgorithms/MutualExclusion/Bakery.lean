import DistributedAlgorithms.MutualExclusion.Model
import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import DistributedAlgorithms.IOA.Invariants
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-! Lynch, *Distributed Algorithms* (1996), §10.7, pp. 296–300, Lemmas 10.24–10.27
and Theorem 10.28: Lamport's Bakery mutual exclusion algorithm in the Chapter 9
**atomic** single-writer multi-reader shared-memory model.

Scope note:
- All safety and liveness theorems in this module are explicitly proved for the
  Chapter 9 atomic single-writer register semantics.
- The trying-time bound also uses the active process deadlines and first-return
  deadlines of the timed execution model.

Scan convention (a fixed implementation permitted by the text):
- Both the doorway `number` scan and the post-doorway peer wait loop traverse
  peers `j ≠ i` in strictly increasing index order `0, ..., i - 1, i + 1, ..., n - 1`
  via `findPeer`.
- Empty peer scans (the singleton `n = 1` case) bypass directly to `writeNum 0`
  and `grant t`, respectively.
- Every register access is an individual atomic read or write; processes never
  read their own registers, never write peer registers, and never test two
  registers at once.
- On a failed `number` poll in `waitNum k t`, control stays in `waitNum k t`
  without retesting `choosing k`. -/

namespace DistributedAlgorithms.MutualExclusion.Bakery

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-! ### Shared Registers, Lexicographic Ticket Order, and Peer Traversal -/

/-- Single-writer multi-reader registers owned by processes in `Fin n`. -/
inductive Reg (n : Nat) where
  | choosing (i : Fin n)
  | number (i : Fin n)
  deriving DecidableEq

abbrev Reg.Value : Reg n → Type
  | .choosing _ => Bool
  | .number _ => Nat

def Reg.owner : Reg n → Fin n
  | .choosing i => i
  | .number i => i

def initReg : (x : Reg n) → Reg.Value x
  | .choosing _ => false
  | .number _ => 0

/-- Strict lexicographic order `(t₁, i) <lex (t₂, j)` on `(ticket, processId)`. -/
abbrev lexLt (t₁ : Nat) (i : Fin n) (t₂ : Nat) (j : Fin n) : Prop :=
  t₁ < t₂ ∨ (t₁ = t₂ ∧ i.val < j.val)

theorem lexLt_asymm {t₁ t₂ : Nat} {i j : Fin n}
    (h : lexLt t₁ i t₂ j) : ¬ lexLt t₂ j t₁ i := by
  unfold lexLt at h ⊢
  omega

theorem lexLt_total_of_ne {t₁ t₂ : Nat} {i j : Fin n} (hne : i ≠ j) :
    lexLt t₁ i t₂ j ∨ lexLt t₂ j t₁ i := by
  have hv : i.val ≠ j.val := fun eq => hne (Fin.ext eq)
  unfold lexLt
  omega

/-- Small source-based contrast: equal tickets break ties strictly by process index. -/
theorem same_ticket_tie_breaks_by_index (t : Nat) (i j : Fin n) :
    lexLt t i t j ↔ i.val < j.val := by
  unfold lexLt
  omega

/-- Smallest peer index `k ≥ m` with `k ≠ i`, if one exists. -/
def findPeer (i : Fin n) (m : Nat) : Option (Fin n) :=
  if h1 : m < n then
    if m = i.val then
      if h3 : m + 1 < n then some ⟨m + 1, h3⟩ else none
    else
      some ⟨m, h1⟩
  else
    none

def firstPeer (i : Fin n) : Option (Fin n) := findPeer i 0
def nextPeer (i k : Fin n) : Option (Fin n) := findPeer i (k.val + 1)

theorem findPeer_ne {i k : Fin n} {m : Nat} (h : findPeer i m = some k) : k ≠ i := by
  unfold findPeer at h
  split at h
  · split at h
    · split at h
      · cases h; intro eq
        have he : m + 1 = i.val := congrArg Fin.val eq
        omega
      · cases h
    · cases h; intro eq
      have he : m = i.val := congrArg Fin.val eq
      contradiction
  · cases h

theorem findPeer_ge {i k : Fin n} {m : Nat} (h : findPeer i m = some k) : m ≤ k.val := by
  unfold findPeer at h
  split at h
  · split at h
    · split at h
      · cases h; change m ≤ m + 1; omega
      · cases h
    · cases h; exact Nat.le_refl m
  · cases h

theorem findPeer_lt_iff {i k j : Fin n} {m : Nat} (h : findPeer i m = some k) (hne : j ≠ i) :
    j.val < k.val ↔ j.val < m := by
  have hv : j.val ≠ i.val := fun eq => hne (Fin.ext eq)
  unfold findPeer at h
  split at h
  · split at h
    · split at h
      · cases h; change j.val < m + 1 ↔ j.val < m; omega
      · cases h
    · cases h; rfl
  · cases h

theorem findPeer_none {i j : Fin n} {m : Nat} (h : findPeer i m = none) (hne : j ≠ i) :
    j.val < m := by
  have hv : j.val ≠ i.val := fun eq => hne (Fin.ext eq)
  have hj := j.isLt
  unfold findPeer at h
  split at h
  · split at h
    · split at h
      · cases h
      · omega
    · cases h
  · omega

/-! ### Control States and Scan Transitions -/

/-- Local process state. Own published ticket is retained in post-publication
control states and proved equal to `number i` until `resetNumber`. -/
inductive PC (n : Nat) where
  | rem
  | setChoosing
  | scanNum (k : Fin n) (acc : Nat)
  | writeNum (acc : Nat)
  | clearChoosing (t : Nat)
  | waitChoosing (k : Fin n) (t : Nat)
  | waitNum (k : Fin n) (t : Nat)
  | grant (t : Nat)
  | critical (t : Nat)
  | reset (t : Nat)
  | done
  deriving DecidableEq

def PC.region : PC n → Region
  | .rem => .remainder
  | .critical _ => .critical
  | .reset _ | .done => .exit
  | _ => .trying

def PC.choosing : PC n → Bool
  | .scanNum _ _ | .writeNum _ | .clearChoosing _ => true
  | _ => false

def PC.ticket : PC n → Nat
  | .clearChoosing t | .waitChoosing _ t | .waitNum _ t
  | .grant t | .critical t | .reset t => t
  | _ => 0

def CursorValid (i : Fin n) : PC n → Prop
  | .scanNum k _ => k ≠ i
  | .waitChoosing k _ => k ≠ i
  | .waitNum k _ => k ≠ i
  | _ => True

def PC.ticketValid : PC n → Prop
  | .clearChoosing t | .waitChoosing _ t | .waitNum _ t
  | .grant t | .critical t | .reset t => 0 < t
  | _ => True

/-- Trying states strictly after clearing `choosing` (the post-doorway wait loop and `grant`). -/
def PC.postDoorwayTrying : PC n → Prop
  | .waitChoosing _ _ | .waitNum _ _ | .grant _ => True
  | _ => False

/-- Post-doorway trying or critical states (Lynch Lemma 10.24 scope). -/
def PC.postDoorway : PC n → Prop
  | .waitChoosing _ _ | .waitNum _ _ | .grant _ | .critical _ => True
  | _ => False

/-- Process `i` has observed `choosing j = false` since publishing its current
ticket (either currently in `waitNum j` or past `j`'s two waits on this ticket). -/
def PC.watched (i : Fin n) : PC n → Fin n → Prop
  | .waitChoosing k _, j => j.val < k.val ∧ j ≠ i
  | .waitNum k _, j => j.val ≤ k.val ∧ j ≠ i
  | .grant _, j | .critical _, j => j ≠ i
  | _, _ => False

/-- Process `i` has completed both the `choosing j` and `number j` waits on its
current ticket. -/
def PC.certified (i : Fin n) : PC n → Fin n → Prop
  | .waitChoosing k _, j => j.val < k.val ∧ j ≠ i
  | .waitNum k _, j => j.val < k.val ∧ j ≠ i
  | .grant _, j | .critical _, j => j ≠ i
  | _, _ => False

/-- Doorway bound for a watched peer `j`: if `j` is currently choosing and has
already read `i`'s ticket in this doorway, its accumulated max is at least `t`,
or its freshly published ticket is strictly greater than `t`. -/
def DoorwayBound (t : Nat) (i _j : Fin n) : PC n → Prop
  | .scanNum k acc => i.val < k.val → t ≤ acc
  | .writeNum acc => t ≤ acc
  | .clearChoosing t' => t < t'
  | _ => True

def beginScan (i : Fin n) : PC n :=
  match firstPeer i with
  | some k => .scanNum k 0
  | none => .writeNum 0

def nextScan (i k : Fin n) (acc : Nat) : PC n :=
  match nextPeer i k with
  | some k' => .scanNum k' acc
  | none => .writeNum acc

def beginWait (i : Fin n) (t : Nat) : PC n :=
  match firstPeer i with
  | some k => .waitChoosing k t
  | none => .grant t

def nextWait (i k : Fin n) (t : Nat) : PC n :=
  match nextPeer i k with
  | some k' => .waitChoosing k' t
  | none => .grant t

/-- Small source-based contrast: for `n = 1`, both peer loops are empty and bypassed. -/
theorem singleton_skips_scans (t : Nat) :
    beginScan (n := 1) ⟨0, by omega⟩ = .writeNum 0 ∧
    beginWait (n := 1) ⟨0, by omega⟩ t = .grant t := by
  simp [beginScan, beginWait, firstPeer, findPeer]

@[simp] theorem beginScan_region (i : Fin n) : (beginScan i).region = .trying := by
  unfold beginScan; cases firstPeer i <;> rfl

@[simp] theorem nextScan_region (i k : Fin n) (acc : Nat) : (nextScan i k acc).region = .trying := by
  unfold nextScan; cases nextPeer i k <;> rfl

@[simp] theorem beginWait_region (i : Fin n) (t : Nat) : (beginWait i t).region = .trying := by
  unfold beginWait; cases firstPeer i <;> rfl

@[simp] theorem nextWait_region (i k : Fin n) (t : Nat) : (nextWait i k t).region = .trying := by
  unfold nextWait; cases nextPeer i k <;> rfl

@[simp] theorem beginScan_choosing (i : Fin n) : (beginScan i).choosing = true := by
  unfold beginScan; cases firstPeer i <;> rfl

@[simp] theorem nextScan_choosing (i k : Fin n) (acc : Nat) :
    (nextScan i k acc).choosing = true := by
  unfold nextScan; cases nextPeer i k <;> rfl

@[simp] theorem beginWait_choosing (i : Fin n) (t : Nat) : (beginWait i t).choosing = false := by
  unfold beginWait; cases firstPeer i <;> rfl

@[simp] theorem nextWait_choosing (i k : Fin n) (t : Nat) : (nextWait i k t).choosing = false := by
  unfold nextWait; cases nextPeer i k <;> rfl

@[simp] theorem beginScan_ticket (i : Fin n) : (beginScan i).ticket = 0 := by
  unfold beginScan; cases firstPeer i <;> rfl

@[simp] theorem nextScan_ticket (i k : Fin n) (acc : Nat) : (nextScan i k acc).ticket = 0 := by
  unfold nextScan; cases nextPeer i k <;> rfl

@[simp] theorem beginWait_ticket (i : Fin n) (t : Nat) : (beginWait i t).ticket = t := by
  unfold beginWait; cases firstPeer i <;> rfl

@[simp] theorem nextWait_ticket (i k : Fin n) (t : Nat) : (nextWait i k t).ticket = t := by
  unfold nextWait; cases nextPeer i k <;> rfl

theorem beginScan_cursorValid (i : Fin n) : CursorValid i (beginScan i) := by
  unfold beginScan
  cases h : firstPeer i with
  | none => trivial
  | some k => exact findPeer_ne h

theorem nextScan_cursorValid (i k : Fin n) (acc : Nat) : CursorValid i (nextScan i k acc) := by
  unfold nextScan
  cases h : nextPeer i k with
  | none => trivial
  | some k' => exact findPeer_ne h

theorem beginWait_cursorValid (i : Fin n) (t : Nat) : CursorValid i (beginWait i t) := by
  unfold beginWait
  cases h : firstPeer i with
  | none => trivial
  | some k => exact findPeer_ne h

theorem nextWait_cursorValid (i k : Fin n) (t : Nat) : CursorValid i (nextWait i k t) := by
  unfold nextWait
  cases h : nextPeer i k with
  | none => trivial
  | some k' => exact findPeer_ne h

theorem beginScan_ticketValid (i : Fin n) : (beginScan i).ticketValid := by
  unfold beginScan; cases firstPeer i <;> trivial

theorem nextScan_ticketValid (i k : Fin n) (acc : Nat) : (nextScan i k acc).ticketValid := by
  unfold nextScan; cases nextPeer i k <;> trivial

theorem beginWait_ticketValid (i : Fin n) {t : Nat} (ht : 0 < t) : (beginWait i t).ticketValid := by
  unfold beginWait; cases firstPeer i <;> exact ht

theorem nextWait_ticketValid (i k : Fin n) {t : Nat} (ht : 0 < t) :
    (nextWait i k t).ticketValid := by
  unfold nextWait; cases nextPeer i k <;> exact ht

theorem watched_ne {i j : Fin n} {p : PC n} (h : p.watched i j) : j ≠ i := by
  cases p with
  | waitChoosing _ _ | waitNum _ _ => exact h.2
  | grant _ | critical _ => exact h
  | _ => exact False.elim h

theorem certified_ne {i j : Fin n} {p : PC n} (h : p.certified i j) : j ≠ i := by
  cases p with
  | waitChoosing _ _ | waitNum _ _ => exact h.2
  | grant _ | critical _ => exact h
  | _ => exact False.elim h

theorem certified_imp_watched {i j : Fin n} {p : PC n} (h : p.certified i j) : p.watched i j := by
  cases p with
  | waitNum _ _ => exact ⟨Nat.le_of_lt h.1, h.2⟩
  | _ => exact h

theorem not_watched_beginScan (i j : Fin n) : ¬ (beginScan i).watched i j := by
  unfold beginScan; cases firstPeer i <;> simp [PC.watched]

theorem not_watched_nextScan (i k : Fin n) (acc : Nat) (j : Fin n) :
    ¬ (nextScan i k acc).watched i j := by
  unfold nextScan; cases nextPeer i k <;> simp [PC.watched]

theorem not_certified_beginScan (i j : Fin n) : ¬ (beginScan i).certified i j := by
  unfold beginScan; cases firstPeer i <;> simp [PC.certified]

theorem not_certified_nextScan (i k : Fin n) (acc : Nat) (j : Fin n) :
    ¬ (nextScan i k acc).certified i j := by
  unfold nextScan; cases nextPeer i k <;> simp [PC.certified]

theorem not_watched_beginWait (i : Fin n) (t : Nat) (j : Fin n) :
    ¬ (beginWait i t).watched i j := by
  unfold beginWait
  cases h : firstPeer i with
  | none =>
    intro hne
    have := findPeer_none h hne
    omega
  | some k =>
    rintro ⟨hlt, hne⟩
    have := (findPeer_lt_iff h hne).mp hlt
    omega

theorem not_certified_beginWait (i : Fin n) (t : Nat) (j : Fin n) :
    ¬ (beginWait i t).certified i j :=
  fun h => not_watched_beginWait i t j (certified_imp_watched h)

theorem watched_nextWait_iff (i k : Fin n) (t : Nat) (j : Fin n) :
    (nextWait i k t).watched i j ↔ j.val ≤ k.val ∧ j ≠ i := by
  unfold nextWait
  cases h : nextPeer i k with
  | none =>
    constructor
    · intro hne
      have hlt := findPeer_none h hne
      exact ⟨by omega, hne⟩
    · exact fun ⟨_, hne⟩ => hne
  | some k' =>
    constructor
    · rintro ⟨hlt, hne⟩
      have hlt' := (findPeer_lt_iff h hne).mp hlt
      exact ⟨by omega, hne⟩
    · rintro ⟨hle, hne⟩
      exact ⟨(findPeer_lt_iff h hne).mpr (by omega), hne⟩

theorem certified_nextWait_iff (i k : Fin n) (t : Nat) (j : Fin n) :
    (nextWait i k t).certified i j ↔ j.val ≤ k.val ∧ j ≠ i := by
  unfold nextWait
  cases h : nextPeer i k with
  | none =>
    constructor
    · intro hne
      have hlt := findPeer_none h hne
      exact ⟨by omega, hne⟩
    · exact fun ⟨_, hne⟩ => hne
  | some k' =>
    constructor
    · rintro ⟨hlt, hne⟩
      have hlt' := (findPeer_lt_iff h hne).mp hlt
      exact ⟨by omega, hne⟩
    · rintro ⟨hle, hne⟩
      exact ⟨(findPeer_lt_iff h hne).mpr (by omega), hne⟩

theorem doorwayBound_of_choosing_false {t : Nat} {i j : Fin n} {p : PC n}
    (h : p.choosing = false) : DoorwayBound t i j p := by
  cases p <;> simp_all [PC.choosing, DoorwayBound]

theorem doorwayBound_beginScan {t : Nat} {i j : Fin n} (hne : i ≠ j) :
    DoorwayBound t i j (beginScan j) := by
  unfold beginScan
  cases h : firstPeer j with
  | none =>
    have := findPeer_none h hne
    omega
  | some k =>
    intro hlt
    have := (findPeer_lt_iff h hne).mp hlt
    omega

theorem doorwayBound_nextScan {t acc v : Nat} {i j k : Fin n} (hne : i ≠ j)
    (ih : i.val < k.val → t ≤ acc) (heq : i = k → t ≤ v) :
    DoorwayBound t i j (nextScan j k (max acc v)) := by
  unfold nextScan
  cases h : nextPeer j k with
  | none =>
    have hlt := findPeer_none h hne
    change t ≤ max acc v
    by_cases hlt' : i.val < k.val
    · exact le_trans (ih hlt') (Nat.le_max_left acc v)
    · exact le_trans (heq (Fin.ext (by omega))) (Nat.le_max_right acc v)
  | some k' =>
    intro hlt
    have hlt1 := (findPeer_lt_iff h hne).mp hlt
    by_cases hlt' : i.val < k.val
    · exact le_trans (ih hlt') (Nat.le_max_left acc v)
    · exact le_trans (heq (Fin.ext (by omega))) (Nat.le_max_right acc v)

theorem doorwayBound_beginWait (i j : Fin n) (t t' : Nat) :
    DoorwayBound t i j (beginWait j t') := by
  unfold beginWait; cases firstPeer j <;> trivial

theorem doorwayBound_nextWait (i j k : Fin n) (t t' : Nat) :
    DoorwayBound t i j (nextWait j k t') := by
  unfold nextWait; cases nextPeer j k <;> trivial

private theorem rem_of_region_remainder {p : PC n} (h : p.region = .remainder) : p = .rem := by
  cases p <;> simp_all [PC.region]

private theorem critical_of_region_critical {p : PC n} (h : p.region = .critical) :
    ∃ t, p = .critical t := by
  cases p with
  | critical t => exact ⟨t, rfl⟩
  | _ => simp [PC.region] at h

/-! ### Chapter 9 Shared-Memory Signature, Indexed Accesses, and Rules -/

/-- Distinct indexed atomic register accesses:
writes target only `i`'s own `choosing` or `number` register;
reads target only distinct peers' `choosing` or `number` registers. -/
inductive Access (i : Fin n) : Reg n → Type where
  | writeChoosingTrue : Access i (.choosing i)
  | readScanNum (j : Fin n) (ne : j ≠ i) : Access i (.number j)
  | writeNumber : Access i (.number i)
  | writeChoosingFalse : Access i (.choosing i)
  | readWaitChoosing (j : Fin n) (ne : j ≠ i) : Access i (.choosing j)
  | readWaitNum (j : Fin n) (ne : j ≠ i) : Access i (.number j)
  | resetNumber : Access i (.number i)

def Access.writes {i : Fin n} {x : Reg n} : Access i x → Bool
  | .writeChoosingTrue | .writeNumber | .writeChoosingFalse | .resetNumber => true
  | .readScanNum .. | .readWaitChoosing .. | .readWaitNum .. => false

def Access.ready {i : Fin n} {x : Reg n} : Access i x → PC n → Prop
  | .writeChoosingTrue, p => p = .setChoosing
  | .readScanNum k _, p => ∃ acc, p = .scanNum k acc
  | .writeNumber, p => ∃ acc, p = .writeNum acc
  | .writeChoosingFalse, p => ∃ t, p = .clearChoosing t
  | .readWaitChoosing k _, p => ∃ t, p = .waitChoosing k t
  | .readWaitNum k _, p => ∃ t, p = .waitNum k t
  | .resetNumber, p => ∃ t, p = .reset t

def Access.result {i : Fin n} {x : Reg n} :
    (a : Access i x) → PC n → Reg.Value x → PC n × Reg.Value x
  | .writeChoosingTrue, _, _ => (beginScan i, true)
  | .readScanNum k _, .scanNum _ acc, v => (nextScan i k (max acc v), v)
  | .readScanNum _ _, p, v => (p, v)
  | .writeNumber, .writeNum acc, _ => (.clearChoosing (acc + 1), acc + 1)
  | .writeNumber, p, v => (p, v)
  | .writeChoosingFalse, .clearChoosing t, _ => (beginWait i t, false)
  | .writeChoosingFalse, p, v => (p, v)
  | .readWaitChoosing k _, .waitChoosing _ t, b => (if b then .waitChoosing k t else .waitNum k t, b)
  | .readWaitChoosing _ _, p, b => (p, b)
  | .readWaitNum k _, .waitNum _ t, v =>
      (if v = 0 ∨ lexLt t i v k then nextWait i k t else .waitNum k t, v)
  | .readWaitNum _ _, p, v => (p, v)
  | .resetNumber, _, _ => (.done, 0)

theorem Access.result_snd_of_read {i : Fin n} {x : Reg n} (a : Access i x)
    (read : a.writes = false) (p : PC n) (v : Reg.Value x) : (a.result p v).2 = v := by
  cases a with
  | readScanNum _ _ | readWaitChoosing _ _ | readWaitNum _ _ =>
    cases p <;> rfl
  | writeChoosingTrue | writeNumber | writeChoosingFalse | resetNumber => contradiction

/-- Small source-based contrast: a failed `number` poll stays in `waitNum k t`
and does not retest `choosing k`. -/
theorem number_poll_failure_stays_on_waitNum {i k : Fin n} (ne : k ≠ i) (t v : Nat)
    (fail : ¬ (v = 0 ∨ lexLt t i v k)) :
    ((Access.readWaitNum k ne).result (.waitNum k t) v).1 = .waitNum k t := by
  simp [Access.result, fail]

/-- Single-writer permission: process `i` has a write access to register `x` iff `x.owner = i`. -/
theorem reg_write_iff (i : Fin n) (x : Reg n) :
    (∃ a : Access i x, a.writes = true) ↔ x.owner = i := by
  constructor
  · rintro ⟨a, hw⟩
    cases a <;> first | rfl | contradiction
  · intro ho
    cases x with
    | choosing j =>
      change j = i at ho
      subst ho
      exact ⟨.writeChoosingTrue, rfl⟩
    | number j =>
      change j = i at ho
      subst ho
      exact ⟨.writeNumber, rfl⟩

/-- Peer-only read permission: process `i` has a read access to register `x` iff `x.owner ≠ i`. -/
theorem reg_read_iff (i : Fin n) (x : Reg n) :
    (∃ a : Access i x, a.writes = false) ↔ x.owner ≠ i := by
  constructor
  · rintro ⟨a, hw⟩
    cases a with
    | writeChoosingTrue | writeNumber | writeChoosingFalse | resetNumber => contradiction
    | readScanNum _ ne | readWaitChoosing _ ne | readWaitNum _ ne => exact ne
  · intro ne
    cases x with
    | choosing j => exact ⟨.readWaitChoosing j ne, rfl⟩
    | number j => exact ⟨.readScanNum j ne, rfl⟩

abbrev signature (n : Nat) : Signature n where
  Var := Reg n
  Value := Reg.Value
  Proc _ := PC n
  User _ := Region
  Port _ d := match d with | .input => Request | .output => Reply
  Local _ := Empty
  Access := Access
  Private _ := Unit

def portRule {i : Fin n} {d : Direction} :
    (ports (signature n)).Port i d → PC n → PC n → Prop :=
  match d with
  | .input => fun b p q => q = match b with
    | .tryEntry => .setChoosing
    | .release => .reset p.ticket
  | .output => fun b p q => match b with
    | .grant => ∃ t, p = .grant t ∧ q = .critical t
    | .done => p = .done ∧ q = .rem

def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart x v := v = initReg x
  userStart _ u := u = .remainder
  procInit _ := ⟨.rem, rfl⟩
  varInit x := ⟨initReg x, rfl⟩
  userInit _ := ⟨.remainder, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q, w) = a.result p v
  accessTotal _ _ _ _ := ⟨_, _, rfl⟩
  userPort := fun {_ d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩

theorem machine_input_enabled (i : Fin n) (b : Request) (p : PC n) :
    ∃ q, (machine n).port (i := i) (d := .input) b p q :=
  (machine n).procInput b p

variable {U : Collection (signature n)}

abbrev ClosedRun (U : Collection (signature n)) :=
  Path (Config U) (MutualExclusion.Label (signature n))

abbrev localPC (s : Config U) (i : Fin n) : PC n := s.1.proc i
abbrev choosingAt (s : Config U) (i : Fin n) : Bool := s.1.heap (.choosing i)
abbrev numberAt (s : Config U) (i : Fin n) : Nat := s.1.heap (.number i)

/-- Exact precondition, outcome, and frame view of every closed register access step. -/
theorem access_step_iff {s t : Config U} {i x} (a : Access i x) :
    (closed (machine n) U).step s ⟨i, .access x a⟩ t ↔
    (a.ready (localPC s i) ∧ (localPC t i, t.1.heap x) = a.result (localPC s i) (s.1.heap x) ∧
      ∀ y, y ≠ x → t.1.heap y = s.1.heap y) ∧
    (∀ j, j ≠ i → localPC t j = localPC s j) ∧
    t.2 i = s.2 i ∧ ∀ j, j ≠ i → t.2 j = s.2 j :=
  ⟨fun st => ⟨st.1.1, st.1.2, st.2⟩, fun st => ⟨⟨st.1, st.2.1⟩, st.2.2⟩⟩

/-- Every atomic read access leaves the entire shared register heap unchanged. -/
theorem read_preserves_heap {s t : Config U} {i x} (a : Access i x) (read : a.writes = false)
    (step : (closed (machine n) U).step s ⟨i, .access x a⟩ t) : t.1.heap = s.1.heap := by
  obtain ⟨⟨_, out, frame⟩, _⟩ := (access_step_iff a).mp step
  funext y
  by_cases eq : y = x
  · subst eq
    exact (congrArg Prod.snd out).trans (a.result_snd_of_read read _ _)
  · exact frame y eq

private theorem user_step_sys {s t : Config U} {i a}
    (st : (closed (machine n) U).step s ⟨i, .user a⟩ t) :
    (∀ j, localPC t j = localPC s j) ∧ t.1.heap = s.1.heap := by
  refine ⟨fun j => ?_, st.1.1.2⟩
  by_cases eq : j = i
  · subst eq
    exact st.1.1.1
  · exact st.1.2 j eq

/-- Single-writer runtime consequence: no action of process `i` modifies any
register owned by another process. -/
theorem step_preserves_other_regs {s t : Config U} {i op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) {x : Reg n} (ne : x.owner ≠ i) :
    t.1.heap x = s.1.heap x := by
  cases op with
  | user _ => exact congrFun st.1.1.2 x
  | internal a => exact nomatch a
  | port _ _ => exact congrFun st.1.1.2 x
  | access y a =>
    obtain ⟨⟨_, out, frame⟩, _⟩ := (access_step_iff a).mp st
    by_cases h : x = y
    · subst h
      by_cases read : a.writes = false
      · exact (congrArg Prod.snd out).trans (a.result_snd_of_read read _ _)
      · cases a <;> first | exact (ne rfl).elim | exact (read rfl).elim
    · exact frame x h

/-- Frame rule for non-acting processes across every closed transition:
neither their local PC, nor their shared registers, nor their user state changes. -/
theorem step_frame_other {s t : Config U} {i j op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (ne : j ≠ i) :
    localPC t j = localPC s j ∧ choosingAt t j = choosingAt s j ∧
    numberAt t j = numberAt s j ∧ t.2 j = s.2 j := by
  have hch : choosingAt t j = choosingAt s j :=
    step_preserves_other_regs st (x := .choosing j) ne
  have hnum : numberAt t j = numberAt s j :=
    step_preserves_other_regs st (x := .number j) ne
  cases op with
  | user _ => exact ⟨(user_step_sys st).1 j, hch, hnum, st.2.2 j ne⟩
  | internal a => exact nomatch a
  | port _ _ => exact ⟨st.1.2 j ne, hch, hnum, st.2.2 j ne⟩
  | access _ _ => exact ⟨st.1.2 j ne, hch, hnum, st.2.2 j ne⟩

/-! ### Reachable Invariant (History-Free Proof of Lemma 10.24) -/

/-- Reachable state invariant for the atomic single-writer Bakery machine.
`watchedInv` and `certifiedInv` track the doorway/wait ordering without histories. -/
structure Inv (s : Config U) : Prop where
  regionSync : ∀ i, regionAt U s i = (localPC s i).region
  choosingSync : ∀ i, choosingAt s i = (localPC s i).choosing
  numberSync : ∀ i, numberAt s i = (localPC s i).ticket
  cursorValid : ∀ i, CursorValid i (localPC s i)
  ticketValid : ∀ i, (localPC s i).ticketValid
  watchedInv : ∀ i j, (localPC s i).watched i j →
    DoorwayBound (localPC s i).ticket i j (localPC s j)
  certifiedInv : ∀ i j, (localPC s i).certified i j →
    (localPC s j).choosing = false → 0 < (localPC s j).ticket →
    lexLt (localPC s i).ticket i (localPC s j).ticket j

theorem inv_init {s : Config U} (h : (closed (machine n) U).initial s) : Inv s := by
  obtain ⟨⟨hp, hv⟩, hu⟩ := h
  have hp' (i : Fin n) : localPC s i = .rem := hp i
  have hc' (i : Fin n) : choosingAt s i = false := hv (.choosing i)
  have hn' (i : Fin n) : numberAt s i = 0 := hv (.number i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i j hw => ?_, fun i j hc => ?_⟩
  · rw [regionAt, U.remainder (hu i), hp' i]; rfl
  · rw [hc' i, hp' i]; rfl
  · rw [hn' i, hp' i]; rfl
  · rw [hp' i]; trivial
  · rw [hp' i]; trivial
  · rw [hp' i] at hw; exact False.elim hw
  · rw [hp' i] at hc; exact False.elim hc

private theorem watched_of_act {s t : Config U} {act : Fin n}
    (inv : Inv s) (frame : ∀ j, j ≠ act → localPC t j = localPC s j)
    (asWatcher : ∀ j, j ≠ act → (localPC t act).watched act j →
      DoorwayBound (localPC t act).ticket act j (localPC s j))
    (asTarget : ∀ i, i ≠ act → (localPC s i).watched i act →
      DoorwayBound (localPC s i).ticket i act (localPC t act)) :
    ∀ i j, (localPC t i).watched i j →
      DoorwayBound (localPC t i).ticket i j (localPC t j) := by
  intro i j hw
  have hne : j ≠ i := watched_ne hw
  by_cases hi : i = act
  · subst hi
    rw [frame j hne]
    exact asWatcher j hne hw
  · rw [frame i hi] at hw ⊢
    by_cases hj : j = act
    · subst hj
      exact asTarget i hi hw
    · rw [frame j hj]
      exact inv.watchedInv i j hw

private theorem certified_of_act {s t : Config U} {act : Fin n}
    (inv : Inv s) (frame : ∀ j, j ≠ act → localPC t j = localPC s j)
    (asCertifier : ∀ j, j ≠ act → (localPC t act).certified act j →
      (localPC s j).choosing = false → 0 < (localPC s j).ticket →
      lexLt (localPC t act).ticket act (localPC s j).ticket j)
    (asTarget : ∀ i, i ≠ act → (localPC s i).certified i act →
      (localPC t act).choosing = false → 0 < (localPC t act).ticket →
      lexLt (localPC s i).ticket i (localPC t act).ticket act) :
    ∀ i j, (localPC t i).certified i j →
      (localPC t j).choosing = false → 0 < (localPC t j).ticket →
      lexLt (localPC t i).ticket i (localPC t j).ticket j := by
  intro i j hc hch hpos
  have hne : j ≠ i := certified_ne hc
  by_cases hi : i = act
  · subst hi
    rw [frame j hne] at hch hpos ⊢
    exact asCertifier j hne hc hch hpos
  · rw [frame i hi] at hc ⊢
    by_cases hj : j = act
    · subst hj
      exact asTarget i hi hc hch hpos
    · rw [frame j hj] at hch hpos ⊢
      exact inv.certifiedInv i j hc hch hpos

private theorem inv_of_act {s t : Config U} {act : Fin n} {op : Op (ports (signature n)) act}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨act, op⟩ t)
    (hreg : regionAt U t act = (localPC t act).region)
    (hch : choosingAt t act = (localPC t act).choosing)
    (hnum : numberAt t act = (localPC t act).ticket)
    (hcur : CursorValid act (localPC t act))
    (htik : (localPC t act).ticketValid)
    (hww : ∀ j, j ≠ act → (localPC t act).watched act j →
      DoorwayBound (localPC t act).ticket act j (localPC s j))
    (hwt : ∀ i, i ≠ act → (localPC s i).watched i act →
      DoorwayBound (localPC s i).ticket i act (localPC t act))
    (hcw : ∀ j, j ≠ act → (localPC t act).certified act j →
      (localPC s j).choosing = false → 0 < (localPC s j).ticket →
      lexLt (localPC t act).ticket act (localPC s j).ticket j)
    (hct : ∀ i, i ≠ act → (localPC s i).certified i act →
      (localPC t act).choosing = false → 0 < (localPC t act).ticket →
      lexLt (localPC s i).ticket i (localPC t act).ticket act) : Inv t := by
  have frame : ∀ j, j ≠ act → localPC t j = localPC s j := fun j hne => (step_frame_other st hne).1
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    watched_of_act inv frame hww hwt, certified_of_act inv frame hcw hct⟩
  · by_cases eq : j = act
    · subst eq; exact hreg
    · obtain ⟨hp, _, _, hu⟩ := step_frame_other st eq
      rw [regionAt, hu, hp]; exact inv.regionSync j
  · by_cases eq : j = act
    · subst eq; exact hch
    · obtain ⟨hp, hc, _, _⟩ := step_frame_other st eq
      rw [hc, hp]; exact inv.choosingSync j
  · by_cases eq : j = act
    · subst eq; exact hnum
    · obtain ⟨hp, _, hn, _⟩ := step_frame_other st eq
      rw [hn, hp]; exact inv.numberSync j
  · by_cases eq : j = act
    · subst eq; exact hcur
    · rw [frame j eq]; exact inv.cursorValid j
  · by_cases eq : j = act
    · subst eq; exact htik
    · rw [frame j eq]; exact inv.ticketValid j

theorem inv_step {s t : Config U} {a : MutualExclusion.Label (signature n)}
    (inv : Inv s) (st : (closed (machine n) U).step s a t) : Inv t := by
  rcases a with ⟨i, op⟩
  cases op with
  | internal e => exact nomatch e
  | user _ =>
    obtain ⟨hpc, hheap⟩ := user_step_sys st
    refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [regionAt, U.silent st.2.1, hpc i]; exact inv.regionSync i
    · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), hpc i]; exact inv.choosingSync i
    · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), hpc i]; exact inv.numberSync i
    · rw [hpc i]; exact inv.cursorValid i
    · rw [hpc i]; exact inv.ticketValid i
    · intro j _ hw; rw [hpc i] at hw ⊢; exact inv.watchedInv i j hw
    · intro k _ hw; rw [hpc i]; exact inv.watchedInv k i hw
    · intro j _ hc hch hpos; rw [hpc i] at hc ⊢; exact inv.certifiedInv i j hc hch hpos
    · intro k _ hc hch hpos; rw [hpc i] at hch hpos ⊢; exact inv.certifiedInv k i hc hch hpos
  | port d b =>
    have hheap : t.1.heap = s.1.heap := st.1.1.2
    cases d with
    | input =>
      change Request at b
      obtain ⟨hsrc, htgt⟩ := U.sends st.2.1
      cases b with
      | tryEntry =>
        have hp_s : localPC s i = .rem := rem_of_region_remainder ((inv.regionSync i).symm.trans hsrc)
        have hp_t : localPC t i = .setChoosing := st.1.1.1
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hp_t]; exact htgt
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t]; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t]; rfl
        · rw [hp_t]; trivial
        · rw [hp_t]; trivial
        · intro j _ hw; rw [hp_t] at hw; exact False.elim hw
        · intro k _ _; rw [hp_t]; trivial
        · intro j _ hc; rw [hp_t] at hc; exact False.elim hc
        · intro k _ _ _ hpos; rw [hp_t] at hpos; simp [PC.ticket] at hpos
      | release =>
        obtain ⟨tk, hp_s⟩ := critical_of_region_critical ((inv.regionSync i).symm.trans hsrc)
        have hp_t : localPC t i = .reset tk := by
          have h : localPC t i = .reset (localPC s i).ticket := st.1.1.1
          simpa [hp_s, PC.ticket] using h
        have hpos_tk : 0 < tk := by
          have := inv.ticketValid i
          rw [hp_s] at this
          exact this
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hp_t]; exact htgt
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t]; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t]; rfl
        · rw [hp_t]; trivial
        · rw [hp_t]; exact hpos_tk
        · intro j _ hw; rw [hp_t] at hw; exact False.elim hw
        · intro k _ _; rw [hp_t]; trivial
        · intro j _ hc; rw [hp_t] at hc; exact False.elim hc
        · intro k _ hc _ _
          rw [hp_t]
          have h := inv.certifiedInv k i hc
          rw [hp_s] at h
          exact h rfl hpos_tk
    | output =>
      change Reply at b
      have htgt : regionAt U t i = b.target := U.receives st.2.1
      cases b with
      | grant =>
        obtain ⟨tk, hp_s, hp_t⟩ := st.1.1.1
        change localPC s i = .grant tk at hp_s
        change localPC t i = .critical tk at hp_t
        have hpos_tk : 0 < tk := by
          have := inv.ticketValid i
          rw [hp_s] at this
          exact this
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hp_t]; exact htgt
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t]; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t]; rfl
        · rw [hp_t]; trivial
        · rw [hp_t]; exact hpos_tk
        · intro j _ hw
          rw [hp_t] at hw ⊢
          have h := inv.watchedInv i j (by rw [hp_s]; exact hw)
          rw [hp_s] at h
          exact h
        · intro k _ _; rw [hp_t]; trivial
        · intro j _ hc hch hpos
          rw [hp_t] at hc ⊢
          have h := inv.certifiedInv i j (by rw [hp_s]; exact hc) hch hpos
          rw [hp_s] at h
          exact h
        · intro k _ hc _ _
          rw [hp_t]
          have h := inv.certifiedInv k i hc
          rw [hp_s] at h
          exact h rfl hpos_tk
      | done =>
        obtain ⟨hp_s, hp_t⟩ := st.1.1.1
        change localPC s i = .done at hp_s
        change localPC t i = .rem at hp_t
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hp_t]; exact htgt
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t]; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t]; rfl
        · rw [hp_t]; trivial
        · rw [hp_t]; trivial
        · intro j _ hw; rw [hp_t] at hw; exact False.elim hw
        · intro k _ _; rw [hp_t]; trivial
        · intro j _ hc; rw [hp_t] at hc; exact False.elim hc
        · intro k _ _ _ hpos; rw [hp_t] at hpos; simp [PC.ticket] at hpos
  | access x a =>
    obtain ⟨⟨hready, hout, frame⟩, _, hu, _⟩ := (access_step_iff a).mp st
    have hreg_eq : regionAt U t i = regionAt U s i := congrArg U.region hu
    cases a with
    | writeChoosingTrue =>
      change localPC s i = .setChoosing at hready
      rw [hready] at hout
      have hp_t : localPC t i = beginScan i := congrArg Prod.fst hout
      have hch_t : choosingAt t i = true := congrArg Prod.snd hout
      have hnum_t : numberAt t i = numberAt s i := frame (.number i) (by simp)
      refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hreg_eq, inv.regionSync i, hready, hp_t, beginScan_region]; rfl
      · rw [hch_t, hp_t, beginScan_choosing]
      · rw [hnum_t, inv.numberSync i, hready, hp_t, beginScan_ticket]; rfl
      · rw [hp_t]; exact beginScan_cursorValid i
      · rw [hp_t]; exact beginScan_ticketValid i
      · intro j _ hw; rw [hp_t] at hw; exact (not_watched_beginScan i j hw).elim
      · intro k hne _; rw [hp_t]; exact doorwayBound_beginScan hne
      · intro j _ hc; rw [hp_t] at hc; exact (not_certified_beginScan i j hc).elim
      · intro k _ _ hch _; rw [hp_t, beginScan_choosing] at hch; cases hch
    | readScanNum k ne =>
      obtain ⟨acc, hp_s⟩ := hready
      change localPC s i = .scanNum k acc at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i = nextScan i k (max acc (numberAt s k)) := congrArg Prod.fst hout
      have hheap := read_preserves_heap (.readScanNum k ne) rfl st
      refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hreg_eq, inv.regionSync i, hp_s, hp_t, nextScan_region]; rfl
      · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t,
          nextScan_choosing]; rfl
      · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t,
          nextScan_ticket]; rfl
      · rw [hp_t]; exact nextScan_cursorValid i k _
      · rw [hp_t]; exact nextScan_ticketValid i k _
      · intro j _ hw; rw [hp_t] at hw; exact (not_watched_nextScan i k _ j hw).elim
      · intro m hne hw
        rw [hp_t]
        have ih := inv.watchedInv m i hw
        rw [hp_s] at ih
        exact doorwayBound_nextScan hne ih (fun hmk => by
          subst hmk
          exact Nat.le_of_eq (inv.numberSync m).symm)
      · intro j _ hc; rw [hp_t] at hc; exact (not_certified_nextScan i k _ j hc).elim
      · intro m _ _ hch _; rw [hp_t, nextScan_choosing] at hch; cases hch
    | writeNumber =>
      obtain ⟨acc, hp_s⟩ := hready
      change localPC s i = .writeNum acc at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i = .clearChoosing (acc + 1) := congrArg Prod.fst hout
      have hnum_t : numberAt t i = acc + 1 := congrArg Prod.snd hout
      have hch_t : choosingAt t i = choosingAt s i := frame (.choosing i) (by simp)
      refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hreg_eq, inv.regionSync i, hp_s, hp_t]; rfl
      · rw [hch_t, inv.choosingSync i, hp_s, hp_t]; rfl
      · rw [hnum_t, hp_t]; rfl
      · rw [hp_t]; trivial
      · rw [hp_t]; exact Nat.succ_pos acc
      · intro j _ hw; rw [hp_t] at hw; exact False.elim hw
      · intro m _ hw
        rw [hp_t]
        have ih := inv.watchedInv m i hw
        rw [hp_s] at ih
        change (localPC s m).ticket ≤ acc at ih
        change (localPC s m).ticket < acc + 1
        omega
      · intro j _ hc; rw [hp_t] at hc; exact False.elim hc
      · intro m _ _ hch _; rw [hp_t] at hch; cases hch
    | writeChoosingFalse =>
      obtain ⟨tk, hp_s⟩ := hready
      change localPC s i = .clearChoosing tk at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i = beginWait i tk := congrArg Prod.fst hout
      have hch_t : choosingAt t i = false := congrArg Prod.snd hout
      have hnum_t : numberAt t i = numberAt s i := frame (.number i) (by simp)
      have hpos_tk : 0 < tk := by
        have := inv.ticketValid i
        rw [hp_s] at this
        exact this
      refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hreg_eq, inv.regionSync i, hp_s, hp_t, beginWait_region]; rfl
      · rw [hch_t, hp_t, beginWait_choosing]
      · rw [hnum_t, inv.numberSync i, hp_s, hp_t, beginWait_ticket]; rfl
      · rw [hp_t]; exact beginWait_cursorValid i tk
      · rw [hp_t]; exact beginWait_ticketValid i hpos_tk
      · intro j _ hw; rw [hp_t] at hw; exact (not_watched_beginWait i tk j hw).elim
      · intro m _ _; rw [hp_t]; exact doorwayBound_beginWait m i (localPC s m).ticket tk
      · intro j _ hc; rw [hp_t] at hc; exact (not_certified_beginWait i tk j hc).elim
      · intro m _ hc _ _
        rw [hp_t, beginWait_ticket]
        have hw := certified_imp_watched hc
        have hlt := inv.watchedInv m i hw
        rw [hp_s] at hlt
        exact .inl hlt
    | readWaitChoosing k ne =>
      obtain ⟨tk, hp_s⟩ := hready
      change localPC s i = .waitChoosing k tk at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i = if choosingAt s k then .waitChoosing k tk else .waitNum k tk :=
        congrArg Prod.fst hout
      have hheap := read_preserves_heap (.readWaitChoosing k ne) rfl st
      have hpos_tk : 0 < tk := by
        have := inv.ticketValid i
        rw [hp_s] at this
        exact this
      cases hchk : choosingAt s k with
      | true =>
        have hp_eq : localPC t i = localPC s i := by rw [hp_t, hchk, hp_s]; rfl
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hreg_eq, hp_eq]; exact inv.regionSync i
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), hp_eq]; exact inv.choosingSync i
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), hp_eq]; exact inv.numberSync i
        · rw [hp_eq]; exact inv.cursorValid i
        · rw [hp_eq]; exact inv.ticketValid i
        · intro j _ hw; rw [hp_eq] at hw ⊢; exact inv.watchedInv i j hw
        · intro m _ hw; rw [hp_eq]; exact inv.watchedInv m i hw
        · intro j _ hc hch hpos; rw [hp_eq] at hc ⊢; exact inv.certifiedInv i j hc hch hpos
        · intro m _ hc hch hpos; rw [hp_eq] at hch hpos ⊢; exact inv.certifiedInv m i hc hch hpos
      | false =>
        have hp_t' : localPC t i = .waitNum k tk := by rw [hp_t, hchk]; rfl
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hreg_eq, inv.regionSync i, hp_s, hp_t']; rfl
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t']; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t']; rfl
        · rw [hp_t']; exact ne
        · rw [hp_t']; exact hpos_tk
        · intro j hne hw
          rw [hp_t'] at hw ⊢
          rcases hw with ⟨hle, _⟩
          by_cases hlt : j.val < k.val
          · have h := inv.watchedInv i j (by rw [hp_s]; exact ⟨hlt, hne⟩)
            rw [hp_s] at h
            exact h
          · have hjk : j = k := Fin.ext (by omega)
            subst hjk
            exact doorwayBound_of_choosing_false ((inv.choosingSync j).symm.trans hchk)
        · intro m _ _; rw [hp_t']; trivial
        · intro j _ hc hch hpos
          rw [hp_t'] at hc ⊢
          have h := inv.certifiedInv i j (by rw [hp_s]; exact hc) hch hpos
          rw [hp_s] at h
          exact h
        · intro m _ hc _ _
          rw [hp_t']
          have h := inv.certifiedInv m i hc
          rw [hp_s] at h
          exact h rfl hpos_tk
    | readWaitNum k ne =>
      obtain ⟨tk, hp_s⟩ := hready
      change localPC s i = .waitNum k tk at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i =
          if numberAt s k = 0 ∨ lexLt tk i (numberAt s k) k then nextWait i k tk
          else .waitNum k tk := congrArg Prod.fst hout
      have hheap := read_preserves_heap (.readWaitNum k ne) rfl st
      have hpos_tk : 0 < tk := by
        have := inv.ticketValid i
        rw [hp_s] at this
        exact this
      by_cases hcond : numberAt s k = 0 ∨ lexLt tk i (numberAt s k) k
      · have hp_t' : localPC t i = nextWait i k tk := by simpa [hcond] using hp_t
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hreg_eq, inv.regionSync i, hp_s, hp_t', nextWait_region]; rfl
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), inv.choosingSync i, hp_s, hp_t',
            nextWait_choosing]; rfl
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), inv.numberSync i, hp_s, hp_t',
            nextWait_ticket]; rfl
        · rw [hp_t']; exact nextWait_cursorValid i k tk
        · rw [hp_t']; exact nextWait_ticketValid i k hpos_tk
        · intro j _ hw
          rw [hp_t', watched_nextWait_iff] at hw
          rw [hp_t', nextWait_ticket]
          have h := inv.watchedInv i j (by rw [hp_s]; exact hw)
          rw [hp_s] at h
          exact h
        · intro m _ _; rw [hp_t']; exact doorwayBound_nextWait m i k (localPC s m).ticket tk
        · intro j hne hc hch hpos
          rw [hp_t', certified_nextWait_iff] at hc
          rw [hp_t', nextWait_ticket]
          by_cases hlt : j.val < k.val
          · have h := inv.certifiedInv i j (by rw [hp_s]; exact ⟨hlt, hne⟩) hch hpos
            rw [hp_s] at h
            exact h
          · have hjk : j = k := Fin.ext (by omega)
            subst hjk
            rw [inv.numberSync j] at hcond
            rcases hcond with hzero | hlex
            · omega
            · exact hlex
        · intro m _ hc _ _
          rw [hp_t', nextWait_ticket]
          have h := inv.certifiedInv m i hc
          rw [hp_s] at h
          exact h rfl hpos_tk
      · have hp_eq : localPC t i = localPC s i := by
          have : localPC t i = .waitNum k tk := by simpa [hcond] using hp_t
          rw [this, hp_s]
        refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hreg_eq, hp_eq]; exact inv.regionSync i
        · rw [(show choosingAt t i = choosingAt s i from congrFun hheap (.choosing i)), hp_eq]; exact inv.choosingSync i
        · rw [(show numberAt t i = numberAt s i from congrFun hheap (.number i)), hp_eq]; exact inv.numberSync i
        · rw [hp_eq]; exact inv.cursorValid i
        · rw [hp_eq]; exact inv.ticketValid i
        · intro j _ hw; rw [hp_eq] at hw ⊢; exact inv.watchedInv i j hw
        · intro m _ hw; rw [hp_eq]; exact inv.watchedInv m i hw
        · intro j _ hc hch hpos; rw [hp_eq] at hc ⊢; exact inv.certifiedInv i j hc hch hpos
        · intro m _ hc hch hpos; rw [hp_eq] at hch hpos ⊢; exact inv.certifiedInv m i hc hch hpos
    | resetNumber =>
      obtain ⟨tk, hp_s⟩ := hready
      change localPC s i = .reset tk at hp_s
      rw [hp_s] at hout
      have hp_t : localPC t i = .done := congrArg Prod.fst hout
      have hnum_t : numberAt t i = 0 := congrArg Prod.snd hout
      have hch_t : choosingAt t i = choosingAt s i := frame (.choosing i) (by simp)
      refine inv_of_act inv st ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hreg_eq, inv.regionSync i, hp_s, hp_t]; rfl
      · rw [hch_t, inv.choosingSync i, hp_s, hp_t]; rfl
      · rw [hnum_t, hp_t]; rfl
      · rw [hp_t]; trivial
      · rw [hp_t]; trivial
      · intro j _ hw; rw [hp_t] at hw; exact False.elim hw
      · intro m _ _; rw [hp_t]; trivial
      · intro j _ hc; rw [hp_t] at hc; exact False.elim hc
      · intro m _ _ _ hpos; rw [hp_t] at hpos; simp [PC.ticket] at hpos

theorem reachable_inv {s : Config U} (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ => inv_init) (fun _ h st => inv_step h st) s reach

theorem path_inv {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U)) (k : Nat) :
    Inv (r.stateAt k) := by
  induction k with
  | zero => exact inv_init run.1
  | succ k ih =>
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨a, t⟩
      have st := run.2 k a t he
      simpa [Path.stateAt, he] using inv_step ih st

/-- User-region and shared-register alignment on every reachable closed state. -/
theorem reachable_alignment {s : Config U} (reach : Reachable (machine n) U s) :
    (∀ i, regionAt U s i = (localPC s i).region) ∧
    (∀ i, choosingAt s i = (localPC s i).choosing) ∧
    (∀ i, numberAt s i = (localPC s i).ticket) :=
  let inv := reachable_inv reach
  ⟨inv.regionSync, inv.choosingSync, inv.numberSync⟩

/-! ### Lemmas 10.24 and 10.25 (Atomic Model Safety) -/

private theorem postDoorway_choosing_false {p : PC n} (h : p.postDoorway) :
    p.choosing = false := by
  cases p <;> simp_all [PC.postDoorway, PC.choosing]

private theorem postDoorway_ticket_pos {p : PC n} (h : p.postDoorway) (hv : p.ticketValid) :
    0 < p.ticket := by
  cases p <;> simp_all [PC.postDoorway, PC.ticketValid, PC.ticket]

theorem lemma_10_24_of_inv {s : Config U} (inv : Inv s) {i j : Fin n} (hne : i ≠ j)
    (hi : regionAt U s i = .critical) (hj : (localPC s j).postDoorway) :
    lexLt (numberAt s i) i (numberAt s j) j := by
  obtain ⟨ti, hpi⟩ := critical_of_region_critical ((inv.regionSync i).symm.trans hi)
  have hcert : (localPC s i).certified i j := by rw [hpi]; exact hne.symm
  have hch : (localPC s j).choosing = false := postDoorway_choosing_false hj
  have hpos : 0 < (localPC s j).ticket := postDoorway_ticket_pos hj (inv.ticketValid j)
  rw [inv.numberSync i, inv.numberSync j]
  exact inv.certifiedInv i j hcert hch hpos

/-- Lemma 10.24 (Lynch §10.7, p. 298), atomic single-writer register model:
on any reachable state, if process `i` is critical and a distinct process `j`
is post-doorway trying or critical, then `(number_i, i) <lex (number_j, j)` for
their actual published `number` registers. -/
theorem lemma_10_24 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hne : i ≠ j)
    (hi : regionAt U s i = .critical) (hj : (localPC s j).postDoorway) :
    lexLt (numberAt s i) i (numberAt s j) j :=
  lemma_10_24_of_inv (reachable_inv reach) hne hi hj

/-- Lemma 10.25 (Lynch §10.7, p. 298), atomic single-writer register model:
mutual exclusion on all reachable closed states. -/
theorem lemma_10_25 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := by
  by_contra hne
  have inv := reachable_inv reach
  obtain ⟨ti, hpi⟩ := critical_of_region_critical ((inv.regionSync i).symm.trans hi)
  obtain ⟨tj, hpj⟩ := critical_of_region_critical ((inv.regionSync j).symm.trans hj)
  have h1 := lemma_10_24_of_inv inv hne hi (by rw [hpj]; trivial)
  have h2 := lemma_10_24_of_inv inv (Ne.symm hne) hj (by rw [hpi]; trivial)
  exact lexLt_asymm h1 h2

/-! ### Cyclic Discipline, Local Move View, Enabledness, and Quiescence -/

def Cyclic {i : Fin n} (r₁ : Region) : Op (ports (signature n)) i → Region → Prop
  | .port .input b, r₂ => r₁ = b.source ∧ r₂ = b.target
  | .port .output b, r₂ => r₁ = b.source ∧ r₂ = b.target
  | .internal _, r₂ | .access .., r₂ | .user _, r₂ => r₂ = r₁

theorem reachable_cyclic {s t : Config U} (reach : Reachable (machine n) U s) {i op}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    Cyclic (regionAt U s i) op (regionAt U t i) := by
  have inv := reachable_inv reach
  cases op with
  | port d b =>
    cases d with
    | input => exact U.sends st.2.1
    | output =>
      change Reply at b
      refine ⟨?_, U.receives st.2.1⟩
      cases b with
      | grant =>
        obtain ⟨tk, hp, _⟩ := st.1.1.1
        change localPC s i = .grant tk at hp
        rw [inv.regionSync i, hp]; rfl
      | done =>
        have hp : localPC s i = .done := st.1.1.1.1
        rw [inv.regionSync i, hp]; rfl
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨_, _, hu, _⟩ := (access_step_iff a).mp st
    change regionAt U t i = regionAt U s i
    exact congrArg U.region hu
  | user _ => exact U.silent st.2.1

/-- Local step summary of every reachable transition of process `i`. -/
inductive LocalMove (i : Fin n) (ch : Fin n → Bool) (num : Fin n → Nat) :
    PC n → Op (ports (signature n)) i → PC n → Prop where
  | tryEntry : LocalMove i ch num .rem (.port .input .tryEntry) .setChoosing
  | release (t : Nat) : LocalMove i ch num (.critical t) (.port .input .release) (.reset t)
  | grant (t : Nat) : LocalMove i ch num (.grant t) (.port .output .grant) (.critical t)
  | done : LocalMove i ch num .done (.port .output .done) .rem
  | user (a : Unit) (p : PC n) : LocalMove i ch num p (.user a) p
  | writeChoosingTrue :
      LocalMove i ch num .setChoosing (.access (.choosing i) .writeChoosingTrue) (beginScan i)
  | readScanNum (k : Fin n) (ne : k ≠ i) (acc : Nat) :
      LocalMove i ch num (.scanNum k acc) (.access (.number k) (.readScanNum k ne))
        (nextScan i k (max acc (num k)))
  | writeNumber (acc : Nat) :
      LocalMove i ch num (.writeNum acc) (.access (.number i) .writeNumber) (.clearChoosing (acc + 1))
  | writeChoosingFalse (t : Nat) :
      LocalMove i ch num (.clearChoosing t) (.access (.choosing i) .writeChoosingFalse) (beginWait i t)
  | readWaitChoosing (k : Fin n) (ne : k ≠ i) (t : Nat) :
      LocalMove i ch num (.waitChoosing k t) (.access (.choosing k) (.readWaitChoosing k ne))
        (if ch k then .waitChoosing k t else .waitNum k t)
  | readWaitNum (k : Fin n) (ne : k ≠ i) (t : Nat) :
      LocalMove i ch num (.waitNum k t) (.access (.number k) (.readWaitNum k ne))
        (if num k = 0 ∨ lexLt t i (num k) k then nextWait i k t else .waitNum k t)
  | resetNumber (t : Nat) :
      LocalMove i ch num (.reset t) (.access (.number i) .resetNumber) .done

theorem step_to_localMove {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    LocalMove i (choosingAt s) (numberAt s) (localPC s i) op (localPC t i) := by
  cases op with
  | internal e => exact nomatch e
  | user a =>
    have hq : localPC t i = localPC s i := st.1.1.1
    rw [hq]
    exact .user a (localPC s i)
  | port d b =>
    cases d with
    | input =>
      change Request at b
      have hsrc := (U.sends st.2.1).1
      cases b with
      | tryEntry =>
        have hp : localPC s i = .rem := rem_of_region_remainder ((inv.regionSync i).symm.trans hsrc)
        have hq : localPC t i = .setChoosing := st.1.1.1
        rw [hp, hq]; exact .tryEntry
      | release =>
        obtain ⟨tk, hp⟩ := critical_of_region_critical ((inv.regionSync i).symm.trans hsrc)
        have hq : localPC t i = .reset (localPC s i).ticket := st.1.1.1
        rw [hp] at hq ⊢
        rw [hq]; exact .release tk
    | output =>
      change Reply at b
      cases b with
      | grant =>
        obtain ⟨tk, hp, hq⟩ := st.1.1.1
        change localPC s i = .grant tk at hp
        change localPC t i = .critical tk at hq
        rw [hp, hq]; exact .grant tk
      | done =>
        obtain ⟨hp, hq⟩ := st.1.1.1
        change localPC s i = .done at hp
        change localPC t i = .rem at hq
        rw [hp, hq]; exact .done
  | access x a =>
    obtain ⟨⟨hready, hout, _⟩, _⟩ := (access_step_iff a).mp st
    have hq := congrArg Prod.fst hout
    cases a with
    | writeChoosingTrue =>
      change localPC s i = .setChoosing at hready
      rw [hready] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .writeChoosingTrue
    | readScanNum k ne =>
      obtain ⟨acc, hp⟩ := hready
      change localPC s i = .scanNum k acc at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .readScanNum k ne acc
    | writeNumber =>
      obtain ⟨acc, hp⟩ := hready
      change localPC s i = .writeNum acc at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .writeNumber acc
    | writeChoosingFalse =>
      obtain ⟨tk, hp⟩ := hready
      change localPC s i = .clearChoosing tk at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .writeChoosingFalse tk
    | readWaitChoosing k ne =>
      obtain ⟨tk, hp⟩ := hready
      change localPC s i = .waitChoosing k tk at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .readWaitChoosing k ne tk
    | readWaitNum k ne =>
      obtain ⟨tk, hp⟩ := hready
      change localPC s i = .waitNum k tk at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .readWaitNum k ne tk
    | resetNumber =>
      obtain ⟨tk, hp⟩ := hready
      change localPC s i = .reset tk at hp
      rw [hp] at hq ⊢
      change localPC t i = _ at hq
      rw [hq]; exact .resetNumber tk

theorem enabled_of_active_pc {s : Config U} {i : Fin n}
    (valid : CursorValid i (localPC s i)) (act : Active (localPC s i).region) :
    Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  cases hp : localPC s i with
  | rem | critical _ => simp [hp, PC.region, Active] at act
  | setChoosing => exact ⟨.access (.choosing i) .writeChoosingTrue, hp⟩
  | scanNum k acc =>
    have ne : k ≠ i := by simpa [hp, CursorValid] using valid
    exact ⟨.access (.number k) (.readScanNum k ne), acc, hp⟩
  | writeNum acc => exact ⟨.access (.number i) .writeNumber, acc, hp⟩
  | clearChoosing t => exact ⟨.access (.choosing i) .writeChoosingFalse, t, hp⟩
  | waitChoosing k t =>
    have ne : k ≠ i := by simpa [hp, CursorValid] using valid
    exact ⟨.access (.choosing k) (.readWaitChoosing k ne), t, hp⟩
  | waitNum k t =>
    have ne : k ≠ i := by simpa [hp, CursorValid] using valid
    exact ⟨.access (.number k) (.readWaitNum k ne), t, hp⟩
  | grant t => exact ⟨.port .output .grant, .critical t, t, hp, rfl⟩
  | reset t => exact ⟨.access (.number i) .resetNumber, t, hp⟩
  | done => exact ⟨.port .output .done, .rem, hp, rfl⟩

theorem not_enabled_of_inactive {s : Config U} {i : Fin n}
    (inv : Inv s) (inact : ¬ Active (regionAt U s i)) :
    ¬ Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  rintro ⟨op, ready⟩
  cases op with
  | port d b =>
    cases d with
    | input => exact ready
    | output =>
      change Reply at b
      cases b with
      | grant =>
        obtain ⟨_, t, hp, _⟩ := ready
        change localPC s i = .grant t at hp
        exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
      | done =>
        obtain ⟨_, hp, _⟩ := ready
        change localPC s i = .done at hp
        exact inact (by rw [inv.regionSync i, hp]; exact .inr rfl)
  | internal a => exact nomatch a
  | user _ => exact ready
  | access x a =>
    cases a with
    | writeChoosingTrue =>
      change localPC s i = .setChoosing at ready
      exact inact (by rw [inv.regionSync i, ready]; exact .inl rfl)
    | readScanNum k _ =>
      obtain ⟨acc, hp⟩ := ready
      change localPC s i = .scanNum k acc at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | writeNumber =>
      obtain ⟨acc, hp⟩ := ready
      change localPC s i = .writeNum acc at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | writeChoosingFalse =>
      obtain ⟨t, hp⟩ := ready
      change localPC s i = .clearChoosing t at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | readWaitChoosing k _ =>
      obtain ⟨t, hp⟩ := ready
      change localPC s i = .waitChoosing k t at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | readWaitNum k _ =>
      obtain ⟨t, hp⟩ := ready
      change localPC s i = .waitNum k t at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inl rfl)
    | resetNumber =>
      obtain ⟨t, hp⟩ := ready
      change localPC s i = .reset t at hp
      exact inact (by rw [inv.regionSync i, hp]; exact .inr rfl)

/-! ### Fairness, Tail/Rank Infrastructure, and Doorway Completion -/

abbrev Now (r : ClosedRun U) (k : Nat) (i : Fin n) : PC n := localPC (r.stateAt k) i

def ProcessFair (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

def Tail (P : Nat → Prop) : Prop := ∃ k, ∀ l ≥ k, P l

theorem Tail.and {P Q : Nat → Prop} (p : Tail P) (q : Tail Q) : Tail (fun l => P l ∧ Q l) := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  exact ⟨max a b, fun l h => ⟨ha l ((le_max_left ..).trans h), hb l ((le_max_right ..).trans h)⟩⟩

theorem Tail.map {P Q : Nat → Prop} (p : Tail P) (h : ∀ l, P l → Q l) : Tail Q := by
  obtain ⟨k, hk⟩ := p
  exact ⟨k, fun l hl => h l (hk l hl)⟩

theorem tail_all {P : Fin n → Nat → Prop} (each : ∀ i, Tail (P i)) :
    Tail (fun l => ∀ i, P i l) := by
  classical
  choose k hk using each
  exact ⟨Finset.univ.sup k, fun l hl i =>
    hk i l ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans hl)⟩

theorem rank_constant (w : Nat → Nat) (desc : Tail (fun k => w (k + 1) ≤ w k)) :
    ∃ v, Tail (fun k => w k = v) := by
  obtain ⟨b, hb⟩ := desc
  let P v := ∃ k ≥ b, w k = v
  have ex : ∃ v, P v := ⟨_, b, le_rfl, rfl⟩
  classical
  obtain ⟨k, bk, hk⟩ := Nat.find_spec ex
  refine ⟨_, k, fun l kl =>
    le_antisymm (?_ : w l ≤ Nat.find ex) (Nat.find_min' ex ⟨l, bk.trans kl, rfl⟩)⟩
  induction kl with
  | refl => exact hk.le
  | step h ih => exact (hb _ (bk.trans h)).trans ih

theorem fair_rank {r : ClosedRun U} (fair : ProcessFair r) (i : Fin n) (w : PC n → Nat)
    (desc : Tail (fun k => w (Now r (k + 1) i) ≤ w (Now r k i)))
    (enabled : Tail (fun k => w (Now r k i) ≠ 0 → Enabled (machine n) U (r.stateAt k) i))
    (drop : Tail (fun k => ∀ op t, r.events.get? k = some (⟨i, op⟩, t) →
      processOp op = true → w (Now r k i) ≠ 0 → w (Now r (k + 1) i) < w (Now r k i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  obtain ⟨v, stable⟩ := rank_constant (fun k => w (Now r k i)) desc
  by_cases zero : v = 0
  · simpa [zero] using stable
  obtain ⟨b, hb⟩ := (stable.and enabled).and drop
  obtain ⟨k, bk, op, t, own, he⟩ := fair i b (fun k bk =>
    (hb k bk).1.2 (by rwa [(hb k bk).1.1]))
  have lt := (hb k bk).2 op t he own (by rwa [(hb k bk).1.1])
  rw [(hb k bk).1.1, (hb (k + 1) (by omega)).1.1] at lt
  omega

def Desc {i : Fin n} (w : PC n → Nat) (p : PC n) (op : Op (ports (signature n)) i) (q : PC n) :
    Prop :=
  w q ≤ w p ∧ (processOp op = true → w p ≠ 0 → w q < w p)

private theorem ranked {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) (i : Fin n) (w : PC n → Nat)
    (active : Tail (fun k => w (Now r k i) ≠ 0 → Active (Now r k i).region))
    (moves : Tail (fun k => ∀ {op t}, r.events.get? k = some (⟨i, op⟩, t) →
      LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
        (Now r k i) op (Now r (k + 1) i) →
      Desc w (Now r k i) op (Now r (k + 1) i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  apply fair_rank fair i w
  · apply moves.map
    intro k hm
    cases he : r.events.get? k with
    | none =>
      have eq : Now r (k + 1) i = Now r k i := by simp only [Now, Path.stateAt, he]
      rw [eq]
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 k ⟨j, op⟩ t he
      have hpost : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have m : LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
            (Now r k i) op (Now r (k + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run k) st
        exact (hm he m).1
      · have hpc : Now r (k + 1) i = Now r k i := by
          simp only [Now, hpost]
          exact (step_frame_other st eq).1
        rw [hpc]
  · exact active.map fun k h nz =>
      enabled_of_active_pc ((path_inv run k).cursorValid i) (h nz)
  · apply moves.map
    intro k hm op t he own nz
    have st := run.2 k ⟨i, op⟩ t he
    have hpost : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    have m : LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
        (Now r k i) op (Now r (k + 1) i) := by
      simp only [Now, hpost]
      exact step_to_localMove (path_inv run k) st
    exact (hm he m).2 own nz

/-! ### Individual and Global Exit Progress -/

private def exitWeight : PC n → Nat
  | .reset _ => 2
  | .done => 1
  | _ => 0

private theorem exitWeight_pos_move {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (pos : exitWeight p ≠ 0) (nd : op ≠ .port .output .done) : exitWeight q ≠ 0 := by
  cases m <;> simp_all [exitWeight]

private theorem exitWeight_desc_move {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (pos : exitWeight p ≠ 0) : Desc exitWeight p op q := by
  cases m <;> simp_all [Desc, exitWeight, processOp]

/-- Unconditional individual exit progress: an exiting process completes `resetNumber`
and emits its own `done` reply regardless of peer behavior (including permanently
retaining holders). -/
theorem individual_exit_progress {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (exiting : (Now r k i).region = .exit) : ∃ l ≥ k, ReplyAt r l i .done := by
  by_contra never
  have nd : ∀ l ≥ k, ¬ ReplyAt r l i .done := fun l le h => never ⟨l, le, h⟩
  have pos : ∀ l ≥ k, exitWeight (Now r l i) ≠ 0 := by
    intro l le
    induction le with
    | refl => cases hp : Now r k i <;> simp_all [PC.region, exitWeight]
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [Now, localPC, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have st := run.2 l ⟨j, op⟩ t he
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        by_cases eq : i = j
        · subst eq
          have m : LocalMove i (choosingAt (r.stateAt l)) (numberAt (r.stateAt l))
              (Now r l i) op (Now r (l + 1) i) := by
            simp only [Now, hpost]
            exact step_to_localMove (path_inv run l) st
          exact exitWeight_pos_move m ih (fun h => nd l le ⟨t, h ▸ he⟩)
        · rw [Now, hpost, (step_frame_other st eq).1]
          exact ih
  obtain ⟨b, hb⟩ := ranked run fair i exitWeight
    (⟨k, fun l _ h => by cases hp : Now r l i <;> simp_all [exitWeight, PC.region, Active]⟩)
    (⟨k, fun l le _ _ _ m => exitWeight_desc_move m (pos l le)⟩)
  exact pos (max b k) (le_max_right ..) (hb _ (le_max_left ..))

/-- Lemma 10.26 (exit progress, Lynch §10.7, pp. 298–299), atomic single-writer model. -/
theorem lemma_10_26_exit_progress {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  have hpc : (Now r k i).region = .exit := ((path_inv fair.1 k).regionSync i).symm.trans hi
  obtain ⟨l, hl, t, he⟩ := individual_exit_progress fair.1 (processFair_of_partition classes fair.2) hpc
  exact ⟨l, hl, i, t, he⟩

/-! ### Doorway Completion and Lemma 10.26 (Global Trying Progress) -/

private def doorWeight : PC n → Nat
  | .setChoosing => n + 3
  | .scanNum k _ => (n - k.val) + 2
  | .writeNum _ => 2
  | .clearChoosing _ => 1
  | _ => 0

private theorem doorWeight_beginScan (i : Fin n) : doorWeight (beginScan i) < n + 3 := by
  unfold beginScan
  cases firstPeer i with
  | none => simp [doorWeight]
  | some k => simp [doorWeight]

private theorem doorWeight_nextScan (i k : Fin n) (acc : Nat) :
    doorWeight (nextScan i k acc) < (n - k.val) + 2 := by
  unfold nextScan
  cases h : nextPeer i k with
  | none =>
    have hk := k.isLt
    simp [doorWeight]
  | some k' =>
    have hge := findPeer_ge h
    have hk' := k'.isLt
    simp [doorWeight]; omega

private theorem doorWeight_beginWait (i : Fin n) (t : Nat) : doorWeight (beginWait i t) = 0 := by
  unfold beginWait; cases firstPeer i <;> rfl

private theorem doorWeight_nextWait (i k : Fin n) (t : Nat) : doorWeight (nextWait i k t) = 0 := by
  unfold nextWait; cases nextPeer i k <;> rfl

private theorem doorWeight_desc_move {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (htry : p.region = .trying) : Desc doorWeight p op q := by
  cases m with
  | tryEntry | release _ | done | resetNumber _ => simp [PC.region] at htry
  | user _ _ => exact ⟨le_rfl, fun own _ => by simp [processOp] at own⟩
  | grant _ => exact ⟨by simp [doorWeight], fun _ nz => by simp [doorWeight] at nz⟩
  | writeChoosingTrue =>
    have hlt := doorWeight_beginScan i
    exact ⟨hlt.le, fun _ _ => hlt⟩
  | readScanNum k _ acc =>
    have hlt := doorWeight_nextScan i k (max acc (num k))
    exact ⟨hlt.le, fun _ _ => hlt⟩
  | writeNumber _ =>
    exact ⟨by simp [doorWeight], fun _ _ => by simp [doorWeight]⟩
  | writeChoosingFalse t =>
    have hz := doorWeight_beginWait i t
    exact ⟨by change doorWeight (beginWait i t) ≤ 1; omega,
      fun _ _ => by change doorWeight (beginWait i t) < 1; omega⟩
  | readWaitChoosing k _ _ =>
    cases ch k <;> exact ⟨by simp [doorWeight], fun _ nz => by simp [doorWeight] at nz⟩
  | readWaitNum k _ t =>
    by_cases hcond : num k = 0 ∨ lexLt t i (num k) k
    · simp only [hcond, ↓reduceIte]
      have hz := doorWeight_nextWait i k t
      exact ⟨by rw [hz]; exact Nat.zero_le _, fun _ nz => by simp [doorWeight] at nz⟩
    · simp only [hcond, ↓reduceIte]
      exact ⟨le_rfl, fun _ nz => by simp [doorWeight] at nz⟩

/-- Auxiliary same-request doorway completion: any process that remains in the
trying region from step `b` onward eventually reaches and stays in its
post-doorway wait/grant states under process fairness. -/
theorem doorway_finishes {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {b : Nat} {i : Fin n}
    (stays : ∀ l ≥ b, (Now r l i).region = .trying) :
    Tail (fun l => (Now r l i).postDoorwayTrying) := by
  have zero : Tail (fun l => doorWeight (Now r l i) = 0) := by
    apply ranked run fair i doorWeight
    · exact ⟨b, fun l le _ => .inl (stays l le)⟩
    · exact ⟨b, fun l le _ _ _ m => doorWeight_desc_move m (stays l le)⟩
  obtain ⟨d, hd⟩ := zero
  refine ⟨max b d, fun l hl => ?_⟩
  have hreg := stays l ((le_max_left b d).trans hl)
  have hzero := hd l ((le_max_right b d).trans hl)
  cases hp : Now r l i <;> simp_all [PC.region, doorWeight, PC.postDoorwayTrying]

/-- Once a process remains in post-doorway trying states, its ticket is constant. -/
theorem ticket_const_of_postDoorwayTrying {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {b : Nat} {i : Fin n}
    (post : ∀ l ≥ b, (Now r l i).postDoorwayTrying) :
    ∀ l ≥ b, (Now r l i).ticket = (Now r b i).ticket := by
  intro l le
  induction le with
  | refl => rfl
  | @step m hm ih =>
    rw [← ih]
    cases he : r.events.get? m with
    | none => simp [Now, localPC, Path.stateAt, he]
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 m ⟨j, op⟩ t he
      have hpost : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have h1 := post m hm
        have h2 := post (m + 1) (Nat.le_succ_of_le hm)
        have mv : LocalMove i (choosingAt (r.stateAt m)) (numberAt (r.stateAt m))
            (Now r m i) op (Now r (m + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run m) st
        generalize hp' : Now r m i = p at h1 mv ⊢
        generalize hq' : Now r (m + 1) i = q at h2 mv ⊢
        cases mv with
        | user _ _ => rfl
        | readWaitChoosing k _ _ => cases choosingAt (r.stateAt m) k <;> rfl
        | readWaitNum k _ tk =>
          split
          · exact nextWait_ticket i k tk
          · rfl
        | grant _ => simp [PC.postDoorwayTrying] at h2
        | tryEntry | release _ | done | writeChoosingTrue | readScanNum _ _ _         | writeNumber _ | writeChoosingFalse _ | resetNumber _ =>
          simp [PC.postDoorwayTrying] at h1
      · simp only [Now, hpost, (step_frame_other st eq).1]

private theorem postDoorwayTrying_imp_postDoorway {p : PC n} (h : p.postDoorwayTrying) :
    p.postDoorway := by
  cases p <;> simp_all [PC.postDoorwayTrying, PC.postDoorway]

private theorem postDoorwayTrying_imp_trying {p : PC n} (h : p.postDoorwayTrying) :
    p.region = .trying := by
  cases p <;> simp_all [PC.postDoorwayTrying, PC.region]

private def stage : PC n → Nat
  | .critical _ => 4
  | .reset _ => 3
  | .done => 2
  | .rem => 1
  | _ => 0

@[simp] private theorem stage_beginScan (i : Fin n) : stage (beginScan i) = 0 := by
  unfold beginScan; cases firstPeer i <;> rfl

@[simp] private theorem stage_nextScan (i k : Fin n) (acc : Nat) :
    stage (nextScan i k acc) = 0 := by
  unfold nextScan; cases nextPeer i k <;> rfl

@[simp] private theorem stage_beginWait (i : Fin n) (t : Nat) : stage (beginWait i t) = 0 := by
  unfold beginWait; cases firstPeer i <;> rfl

@[simp] private theorem stage_nextWait (i k : Fin n) (t : Nat) : stage (nextWait i k t) = 0 := by
  unfold nextWait; cases nextPeer i k <;> rfl

private theorem stage_move {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (ng : op ≠ .port .output .grant) : stage q ≤ stage p := by
  cases m with
  | user _ _ => exact le_rfl
  | tryEntry | release _ | done | resetNumber _ => simp [stage]
  | grant _ => exact (ng rfl).elim
  | writeChoosingTrue => exact (stage_beginScan i).le
  | readScanNum k _ acc => exact (stage_nextScan i k (max acc (num k))).le
  | writeNumber _ => simp [stage]
  | writeChoosingFalse t => exact (stage_beginWait i t).le
  | readWaitChoosing k _ _ => cases ch k <;> simp [stage]
  | readWaitNum k _ t =>
    split
    · exact (stage_nextWait i k t).le
    · exact le_rfl

private theorem stage_changes {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (own : processOp op = true) (nz : stage p ≠ 0) (nr : stage p ≠ 1)
    (small : stage p < 4) : stage q ≠ stage p := by
  cases m <;> simp_all [stage, processOp]

private theorem stage_one_rem {p : PC n} (h : stage p = 1) : p = .rem := by
  cases p <;> simp_all [stage]

private theorem stage_zero_trying {p : PC n} (h : stage p = 0) : p.region = .trying := by
  cases p <;> simp_all [stage, PC.region]

private theorem stages {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant)
    (nc : ∀ j, (Now r k j).region ≠ .critical) (i : Fin n) :
    ∃ v, (v = 0 ∨ v = 1) ∧ Tail (fun l => stage (Now r l i) = v) ∧
      v ≤ stage (Now r k i) := by
  have down (l : Nat) (le : k ≤ l) : stage (Now r (l + 1) i) ≤ stage (Now r l i) := by
    cases he : r.events.get? l with
    | none => simp [Now, localPC, Path.stateAt, he]
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 l ⟨j, op⟩ t he
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        have m : LocalMove i (choosingAt (r.stateAt l)) (numberAt (r.stateAt l))
            (Now r l i) op (Now r (l + 1) i) := by
          simp only [Now, hpost]
          exact step_to_localMove (path_inv run l) st
        exact stage_move m (fun h => ng l le ⟨i, t, h ▸ he⟩)
      · rw [Now, hpost, (step_frame_other st eq).1]
  obtain ⟨v, b, hb⟩ := rank_constant (fun l => stage (Now r l i)) ⟨k, down⟩
  have bound (l : Nat) (le : k ≤ l) : stage (Now r l i) ≤ stage (Now r k i) := by
    induction le with
    | refl => exact le_rfl
    | step le ih => exact (down _ le).trans ih
  have lim : v ≤ stage (Now r k i) :=
    hb _ (le_max_left b k) ▸ bound _ (le_max_right b k)
  refine ⟨v, ?_, ⟨b, hb⟩, lim⟩
  by_contra bad
  have hv0 : v ≠ 0 := fun h => bad (.inl h)
  have hv1 : v ≠ 1 := fun h => bad (.inr h)
  have small : stage (Now r k i) < 4 := by
    specialize nc i
    cases h : Now r k i <;> simp_all [PC.region, stage]
  have enabled (l : Nat) (le : l ≥ b) : Enabled (machine n) U (r.stateAt l) i := by
    apply enabled_of_active_pc ((path_inv run l).cursorValid i)
    have hst := hb l le
    cases h : Now r l i <;> simp_all [stage, PC.region, Active]
    omega
  obtain ⟨l, le, op, t, own, he⟩ := fair i b enabled
  have st := run.2 l ⟨i, op⟩ t he
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have m : LocalMove i (choosingAt (r.stateAt l)) (numberAt (r.stateAt l))
      (Now r l i) op (Now r (l + 1) i) := by
    simp only [Now, hpost]
    exact step_to_localMove (path_inv run l) st
  have h := hb l le
  have h' := hb (l + 1) (by omega)
  exact stage_changes m own (by omega) (by omega) (by omega) (h'.trans h.symm)

private def Fixed (T : Fin n → Bool) (s : Config U) : Prop :=
  ∀ i, (T i = true → (localPC s i).region = .trying) ∧ (T i = false → localPC s i = .rem)

private theorem cohort {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant)
    (nc : ∀ j, (Now r k j).region ≠ .critical)
    (trying : (Now r k i).region = .trying) :
    ∃ T : Fin n → Bool, T i = true ∧ Tail (fun l => Fixed T (r.stateAt l)) := by
  choose v hv hs least using stages run fair ng nc
  let T j := decide (v j = 0)
  have zero_i : stage (Now r k i) = 0 := by
    cases h : Now r k i <;> simp_all [PC.region, stage]
  have hvi : v i = 0 := by
    have := least i
    omega
  refine ⟨T, by simp [T, hvi], ?_⟩
  apply (tail_all hs).map
  intro l hl j
  constructor
  · intro on
    have hvj : v j = 0 := by simpa [T] using on
    apply stage_zero_trying
    rw [← hvj]; exact hl j
  · intro off
    apply stage_one_rem
    rw [hl j]
    rcases hv j with z | o
    · simp [T, z] at off
    · exact o

private theorem lexLt_iff_code {i j : Fin n} {t₁ t₂ : Nat} :
    lexLt t₁ i t₂ j ↔ t₁ * n + i.val < t₂ * n + j.val := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · rintro (hlt | ⟨rfl, hlt⟩)
    · have hmul : (t₁ + 1) * n ≤ t₂ * n := Nat.mul_le_mul_right n hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · omega
  · intro hlt
    by_cases h1 : t₁ < t₂
    · exact .inl h1
    · by_cases h2 : t₁ = t₂
      · exact .inr ⟨h2, by subst h2; omega⟩
      · have hgt : t₂ + 1 ≤ t₁ := by omega
        have hmul : (t₂ + 1) * n ≤ t₁ * n := Nat.mul_le_mul_right n hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

private theorem exists_min_lex {P : Fin n → Prop} (t : Fin n → Nat) (h : ∃ i, P i) :
    ∃ m, P m ∧ ∀ j : Fin n, P j → j ≠ m → lexLt (t m) m (t j) j := by
  classical
  have hex : ∃ c : Nat, ∃ i : Fin n, P i ∧ t i * n + i.val = c := by
    obtain ⟨i, hi⟩ := h
    exact ⟨t i * n + i.val, i, hi, rfl⟩
  obtain ⟨m, hPm, hcm⟩ := Nat.find_spec hex
  refine ⟨m, hPm, fun j hPj hne => ?_⟩
  have hle : Nat.find hex ≤ t j * n + j.val := Nat.find_min' hex ⟨j, hPj, rfl⟩
  rw [← hcm] at hle
  rw [lexLt_iff_code]
  by_cases heq : t m * n + m.val = t j * n + j.val
  · exfalso
    have hlt1 : ¬ lexLt (t m) m (t j) j := by rw [lexLt_iff_code]; omega
    have hlt2 : ¬ lexLt (t j) j (t m) m := by rw [lexLt_iff_code]; omega
    rcases lexLt_total_of_ne (t₁ := t m) (t₂ := t j) hne.symm with h1 | h2
    · exact hlt1 h1
    · exact hlt2 h2
  · omega

private def waitWeight : PC n → Nat
  | .waitChoosing k _ => 2 * (n - k.val) + 1
  | .waitNum k _ => 2 * (n - k.val)
  | .grant _ => 1
  | _ => 0

private theorem waitWeight_nextWait (i k : Fin n) (t : Nat) :
    waitWeight (nextWait i k t) < 2 * (n - k.val) := by
  unfold nextWait
  cases h : nextPeer i k with
  | none =>
    have hk := k.isLt
    simp [waitWeight]; omega
  | some k' =>
    have hge := findPeer_ge h
    have hk' := k'.isLt
    simp [waitWeight]; omega

private theorem waitWeight_pos_of_postDoorwayTrying {p : PC n} (h : p.postDoorwayTrying) :
    waitWeight p ≠ 0 := by
  cases p with
  | waitChoosing _ _ => simp [waitWeight]
  | waitNum k _ => have hk := k.isLt; simp [waitWeight]; omega
  | grant _ => simp [waitWeight]
  | _ => simp [PC.postDoorwayTrying] at h

private theorem waitWeight_desc_move {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (hpost : p.postDoorwayTrying) (ng : op ≠ .port .output .grant)
    (hchAll : ∀ j, j ≠ i → ch j = false)
    (hnumAll : ∀ j, j ≠ i → num j = 0 ∨ lexLt p.ticket i (num j) j) :
    Desc waitWeight p op q := by
  cases m with
  | user _ _ => exact ⟨le_rfl, fun own _ => by simp [processOp] at own⟩
  | grant _ => exact (ng rfl).elim
  | readWaitChoosing k ne _ =>
    have hch : ch k = false := hchAll k ne
    simp only [hch, Bool.false_eq_true, ↓reduceIte, Desc, waitWeight]
    exact ⟨by omega, fun _ _ => by omega⟩
  | readWaitNum k ne t =>
    have hcond : num k = 0 ∨ lexLt t i (num k) k := hnumAll k ne
    simp only [hcond, ↓reduceIte]
    have hlt := waitWeight_nextWait i k t
    exact ⟨hlt.le, fun _ _ => hlt⟩
  | tryEntry | release _ | done | writeChoosingTrue | readScanNum _ _ _   | writeNumber _ | writeChoosingFalse _ | resetNumber _ =>
    simp [PC.postDoorwayTrying] at hpost

/-- Lemma 10.26 (trying progress, Lynch §10.7, pp. 298–299), atomic single-writer model:
if some process is trying and none is critical at step `k` of a fair run under
`ProcessTasks`, then some process eventually emits `grant` at or after `k`. -/
theorem lemma_10_26_entry_progress {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noneCrit : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra never
  have ng : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => never ⟨l, le, h⟩
  have pfair := processFair_of_partition classes fair.2
  obtain ⟨i₀, hi₀⟩ := trying
  have htry₀ : (Now r k i₀).region = .trying := ((path_inv fair.1 k).regionSync i₀).symm.trans hi₀
  have hnc : ∀ j, (Now r k j).region ≠ .critical := fun j h =>
    noneCrit j (((path_inv fair.1 k).regionSync j).trans h)
  obtain ⟨T, hTi₀, b₁, hb₁⟩ := cohort fair.1 pfair ng hnc htry₀
  have allPost : Tail (fun l => ∀ j, (T j = true → (Now r l j).postDoorwayTrying) ∧
      (T j = false → Now r l j = .rem)) := by
    apply tail_all
    intro j
    cases hTj : T j with
    | false =>
      exact ⟨b₁, fun l hl => ⟨(fun h => by cases h), fun _ => (hb₁ l hl j).2 hTj⟩⟩
    | true =>
      have stays : ∀ l ≥ b₁, (Now r l j).region = .trying := fun l hl => (hb₁ l hl j).1 hTj
      obtain ⟨d, hd⟩ := doorway_finishes fair.1 pfair stays
      exact ⟨d, fun l hl => ⟨fun _ => hd l hl, fun h => by cases h⟩⟩
  obtain ⟨b₂, hb₂⟩ := allPost
  let b := max k b₂
  have hb : ∀ l ≥ b, ∀ j, (T j = true → (Now r l j).postDoorwayTrying) ∧
      (T j = false → Now r l j = .rem) :=
    fun l hl j => hb₂ l ((le_max_right k b₂).trans hl) j
  let t₀ : Fin n → Nat := fun j => (Now r b j).ticket
  have ticketStable : ∀ j, ∀ l ≥ b, (Now r l j).ticket = t₀ j := by
    intro j l hl
    cases hTj : T j with
    | false =>
      have h1 : Now r l j = .rem := (hb l hl j).2 hTj
      have h2 : Now r b j = .rem := (hb b le_rfl j).2 hTj
      simp [t₀, h1, h2]
    | true =>
      exact ticket_const_of_postDoorwayTrying fair.1 (fun m hm => (hb m hm j).1 hTj) l hl
  obtain ⟨m, hTm, hmin⟩ := exists_min_lex (P := fun j => T j = true) t₀ ⟨i₀, hTi₀⟩
  have zero : Tail (fun l => waitWeight (Now r l m) = 0) := by
    apply ranked fair.1 pfair m waitWeight
    · exact ⟨b, fun l hl _ => .inl (postDoorwayTrying_imp_trying ((hb l hl m).1 hTm))⟩
    · refine ⟨b, fun l hl op t he mv => ?_⟩
      have inv_l := path_inv fair.1 l
      have hpost_m : (Now r l m).postDoorwayTrying := (hb l hl m).1 hTm
      have hng_l : op ≠ .port .output .grant := fun eq =>
        ng l ((le_max_left k b₂).trans hl) ⟨m, t, eq ▸ he⟩
      have hchAll : ∀ j, j ≠ m → choosingAt (r.stateAt l) j = false := by
        intro j _
        rw [inv_l.choosingSync j]
        cases hTj : T j with
        | false => change (Now r l j).choosing = false; rw [(hb l hl j).2 hTj]; rfl
        | true => exact postDoorway_choosing_false (postDoorwayTrying_imp_postDoorway ((hb l hl j).1 hTj))
      have hnumAll : ∀ j, j ≠ m →
          numberAt (r.stateAt l) j = 0 ∨ lexLt (Now r l m).ticket m (numberAt (r.stateAt l) j) j := by
        intro j hne
        rw [inv_l.numberSync j, ticketStable m l hl, ticketStable j l hl]
        cases hTj : T j with
        | false =>
          left
          have hrem : Now r b j = .rem := (hb b le_rfl j).2 hTj
          simp [t₀, hrem, PC.ticket]
        | true =>
          right
          exact hmin j hTj hne
      exact waitWeight_desc_move mv hpost_m hng_l hchAll hnumAll
  obtain ⟨c, hc⟩ := zero
  exact waitWeight_pos_of_postDoorwayTrying ((hb (max b c) (le_max_left ..) m).1 hTm)
    (hc (max b c) (le_max_right ..))

/-- Lemma 10.26 (Lynch §10.7, pp. 298–299), atomic single-writer register model:
combined global trying progress (when no holder is present at the entry boundary)
and exit progress under `ProcessTasks`. -/
theorem lemma_10_26 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    (∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant) ∧
    (∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done) :=
  ⟨lemma_10_26_entry_progress classes fair, lemma_10_26_exit_progress classes fair⟩

/-- The Bakery machine solves mutual exclusion in the Chapter 9 atomic
single-writer register model. -/
theorem solves (n : Nat) : Solves (machine n) where
  mutex _ _ reach _ _ hi hj := lemma_10_25 reach hi hj
  wellFormed _ _ reach _ _ _ st := (reachable_cyclic reach st).1
  quiescent _ _ reach _ inact := not_enabled_of_inactive (reachable_inv reach) inact
  entryProgress _ _ classes _ fair k htry hnc := lemma_10_26_entry_progress classes fair k htry hnc
  exitProgress _ _ classes _ fair k hex := lemma_10_26_exit_progress classes fair k hex

/-! ### Lemma 10.27 (Lockout Freedom) and Theorem 10.28 -/

private theorem trying_persists {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {s : Nat} {i : Fin n} (waiting : At r s i = .trying)
    (never : ∀ l ≥ s, ¬ ReplyAt r l i .grant) :
    ∀ l ≥ s, At r l i = .trying := by
  intro l le
  induction le with
  | refl => exact waiting
  | @step m hm ih =>
    cases he : r.events.get? m with
    | none => simpa only [At, Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 m ⟨j, op⟩ t he
      change regionAt U (r.stateAt (m + 1)) i = .trying
      rw [Path.stateAt, he]
      by_cases eq : i = j
      · subst eq
        cases op with
        | port d b =>
          cases d with
          | input =>
            change Request at b
            have src := (U.sends st.2.1).1
            cases b <;> cases ih.symm.trans src
          | output =>
            change Reply at b
            cases b with
            | grant => exact (never m hm ⟨t, he⟩).elim
            | done =>
              have hp : localPC (r.stateAt m) i = .done := st.1.1.1.1
              have hreg := ((path_inv run m).regionSync i).trans (by rw [hp])
              exact Region.noConfusion (ih.symm.trans hreg)
        | internal a => exact nomatch a
        | user _ => exact (U.silent st.2.1).trans ih
        | access _ _ => exact (congrArg U.region st.2.1).trans ih
      · exact (congrArg U.region (st.2.2 i eq)).trans ih

/-- Transition invariant for any peer `j ≠ i` once `i` stays post-doorway with
fixed positive ticket `t_i`: any doorway started by `j` after that horizon
reads `t_i` and publishes a strictly larger ticket, blocking `j` from granting
before `i`. -/
def HigherAfter (t_i : Nat) (i : Fin n) : PC n → Prop
  | .rem | .setChoosing | .done => True
  | .scanNum k acc => i.val < k.val → t_i ≤ acc
  | .writeNum acc => t_i ≤ acc
  | .clearChoosing t => t_i < t
  | .waitChoosing _ t | .waitNum _ t | .grant t | .critical t | .reset t => t_i < t

private theorem higherAfter_beginScan {t_i : Nat} {i j : Fin n} (hne : i ≠ j) :
    HigherAfter t_i i (beginScan j) := by
  unfold beginScan
  cases h : firstPeer j with
  | none =>
    have := findPeer_none h hne
    omega
  | some k =>
    intro hlt
    have := (findPeer_lt_iff h hne).mp hlt
    omega

private theorem higherAfter_nextScan {t_i acc v : Nat} {i j k : Fin n} (hne : i ≠ j)
    (ih : i.val < k.val → t_i ≤ acc) (heq : i = k → t_i ≤ v) :
    HigherAfter t_i i (nextScan j k (max acc v)) := by
  unfold nextScan
  cases h : nextPeer j k with
  | none =>
    have hlt := findPeer_none h hne
    change t_i ≤ max acc v
    by_cases hlt' : i.val < k.val
    · exact le_trans (ih hlt') (Nat.le_max_left acc v)
    · exact le_trans (heq (Fin.ext (by omega))) (Nat.le_max_right acc v)
  | some k' =>
    intro hlt
    have hlt1 := (findPeer_lt_iff h hne).mp hlt
    by_cases hlt' : i.val < k.val
    · exact le_trans (ih hlt') (Nat.le_max_left acc v)
    · exact le_trans (heq (Fin.ext (by omega))) (Nat.le_max_right acc v)

private theorem higherAfter_beginWait {t_i t : Nat} {i j : Fin n} (hlt : t_i < t) :
    HigherAfter t_i i (beginWait j t) := by
  unfold beginWait; cases firstPeer j <;> exact hlt

private theorem higherAfter_nextWait {t_i t : Nat} {i j k : Fin n} (hlt : t_i < t) :
    HigherAfter t_i i (nextWait j k t) := by
  unfold nextWait; cases nextPeer j k <;> exact hlt

theorem higherAfter_move {t_i : Nat} {i j : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) j} (hne : i ≠ j) (hnum : num i = t_i)
    (m : LocalMove j ch num p op q) (ha : HigherAfter t_i i p) :
    HigherAfter t_i i q := by
  cases m with
  | tryEntry | done | resetNumber _ => trivial
  | user _ _ | release _ | grant _ => exact ha
  | writeChoosingTrue => exact higherAfter_beginScan hne
  | readScanNum k _ acc =>
    exact higherAfter_nextScan hne ha (fun hik => by subst hik; exact Nat.le_of_eq hnum.symm)
  | writeNumber acc =>
    change t_i ≤ acc at ha
    change t_i < acc + 1
    omega
  | writeChoosingFalse _ => exact higherAfter_beginWait ha
  | readWaitChoosing k _ _ => cases ch k <;> exact ha
  | readWaitNum k _ _ =>
    split
    · exact higherAfter_nextWait ha
    · exact ha

private def InCritOrReset : PC n → Prop
  | .critical _ | .reset _ => True
  | _ => False

private theorem critOrReset_or_higher_move {t_i : Nat} {i j : Fin n}
    {ch : Fin n → Bool} {num : Fin n → Nat} {p q : PC n} {op : Op (ports (signature n)) j}
    (hne : i ≠ j) (hnum : num i = t_i) (m : LocalMove j ch num p op q)
    (h : InCritOrReset p ∨ HigherAfter t_i i p) :
    InCritOrReset q ∨ HigherAfter t_i i q := by
  rcases h with hcr | ha
  · cases m with
    | user _ _ => exact .inl hcr
    | release _ => exact .inl trivial
    | resetNumber _ => exact .inr trivial
    | tryEntry | grant _ | done | writeChoosingTrue | readScanNum _ _ _     | writeNumber _ | writeChoosingFalse _ | readWaitChoosing _ _ _ | readWaitNum _ _ _ =>
      simp [InCritOrReset] at hcr
  · exact .inr (higherAfter_move hne hnum m ha)

/-- FIFO exclusion across a peer grant: if `i` is post-doorway with published
ticket `t_i` and `j ≠ i` satisfies `HigherAfter t_i i`, then `j` cannot emit
`grant` (its post-grant critical state would violate Lemma 10.24). -/
theorem no_grant_of_higherAfter {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {l : Nat} {i j : Fin n} {t_i : Nat} (hne : i ≠ j)
    (hpost : (Now r l i).postDoorway) (hnum : numberAt (r.stateAt l) i = t_i)
    (ha : HigherAfter t_i i (Now r l j)) : ¬ ReplyAt r l j .grant := by
  rintro ⟨t, he⟩
  have st := run.2 l ⟨j, .port .output .grant⟩ t he
  obtain ⟨t_j, hpg, hpc⟩ := st.1.1.1
  change localPC (r.stateAt l) j = .grant t_j at hpg
  change localPC t j = .critical t_j at hpc
  have hlt : t_i < t_j := by
    change HigherAfter t_i i (localPC (r.stateAt l) j) at ha
    rw [hpg] at ha
    exact ha
  have inv_t : Inv t := by
    have := path_inv run (l + 1)
    simpa [Path.stateAt, he] using this
  have hcrit_j : regionAt U t j = .critical := (inv_t.regionSync j).trans (by rw [hpc]; rfl)
  have hnum_j : numberAt t j = t_j := (inv_t.numberSync j).trans (by rw [hpc]; rfl)
  obtain ⟨hp_i, _, hnum_i, _⟩ := step_frame_other st hne
  have hpost_i : (localPC t i).postDoorway := by rw [hp_i]; exact hpost
  have hlex := lemma_10_24_of_inv inv_t hne.symm hcrit_j hpost_i
  rw [hnum_j, hnum_i, hnum] at hlex
  unfold lexLt at hlex
  omega

/-- Once `i` stays post-doorway with fixed ticket `t_i` from horizon `d` onward,
any distinct peer `j ≠ i` that grants at `g ≥ d` cannot grant again at any `l > g`. -/
theorem at_most_one_grant_after_horizon {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {d g : Nat} {i j : Fin n} {t_i : Nat}
    (hne : i ≠ j) (hgd : d ≤ g)
    (hpost : ∀ l ≥ d, (Now r l i).postDoorway)
    (hnum : ∀ l ≥ d, numberAt (r.stateAt l) i = t_i)
    (hg : ReplyAt r g j .grant) :
    ∀ l > g, ¬ ReplyAt r l j .grant := by
  obtain ⟨tg, heg⟩ := hg
  have stg := run.2 g ⟨j, .port .output .grant⟩ tg heg
  obtain ⟨t_g, _, hpc_g⟩ := stg.1.1.1
  change localPC tg j = .critical t_g at hpc_g
  have inv_after : ∀ l ≥ g + 1, InCritOrReset (Now r l j) ∨ HigherAfter t_i i (Now r l j) := by
    intro l le
    induction le with
    | refl =>
      left
      have hst : r.stateAt (g + 1) = tg := by simp [Path.stateAt, heg]
      rw [Now, hst, hpc_g]
      trivial
    | @step m hm ih =>
      cases he : r.events.get? m with
      | none => simpa [Now, localPC, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨k, op⟩, t⟩
        have st := run.2 m ⟨k, op⟩ t he
        have hst : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
        by_cases eq : j = k
        · subst eq
          have mv : LocalMove j (choosingAt (r.stateAt m)) (numberAt (r.stateAt m))
              (Now r m j) op (Now r (m + 1) j) := by
            simp only [Now, hst]
            exact step_to_localMove (path_inv run m) st
          exact critOrReset_or_higher_move hne (hnum m (hgd.trans (Nat.le_of_succ_le hm))) mv ih
        · rw [Now, hst, (step_frame_other st eq).1]
          exact ih
  intro l hlg hgrant
  have hdisj := inv_after l (by omega)
  rcases hdisj with hcr | ha
  · obtain ⟨tl, hel⟩ := hgrant
    have stl := run.2 l ⟨j, .port .output .grant⟩ tl hel
    obtain ⟨t_l, hpg, _⟩ := stl.1.1.1
    change localPC (r.stateAt l) j = .grant t_l at hpg
    change InCritOrReset (localPC (r.stateAt l) j) at hcr
    rw [hpg] at hcr
    exact hcr
  · exact no_grant_of_higherAfter run hne (hpost l (by omega)) (hnum l (by omega)) ha hgrant

/-- Lemma 10.27 (Lynch §10.7, p. 299), atomic single-writer register model:
lockout freedom under `ProcessTasks` (individual trying service under
`HoldersReturn`, and unconditional individual exit service even if another
process remains in the critical region forever). -/
theorem lemma_10_27 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) : LockoutFree P := by
  intro r fair
  have pfair := processFair_of_partition classes fair.2
  refine ⟨?_, ?_⟩
  · intro returns s i waiting
    by_contra denied
    have never : ∀ l ≥ s, ¬ ReplyAt r l i .grant := fun l hl h => denied ⟨l, hl, h⟩
    have stays : ∀ l ≥ s, At r l i = .trying := trying_persists fair.1 waiting never
    have staysPC : ∀ l ≥ s, (Now r l i).region = .trying := fun l hl =>
      ((path_inv fair.1 l).regionSync i).symm.trans (stays l hl)
    obtain ⟨d₀, hd₀⟩ := doorway_finishes fair.1 pfair staysPC
    let d := max s d₀
    have hpostTry : ∀ l ≥ d, (Now r l i).postDoorwayTrying := fun l hl =>
      hd₀ l ((le_max_right s d₀).trans hl)
    have hpost : ∀ l ≥ d, (Now r l i).postDoorway := fun l hl =>
      postDoorwayTrying_imp_postDoorway (hpostTry l hl)
    let t_i := (Now r d i).ticket
    have hnum : ∀ l ≥ d, numberAt (r.stateAt l) i = t_i := fun l hl =>
      ((path_inv fair.1 l).numberSync i).trans
        (ticket_const_of_postDoorwayTrying fair.1 hpostTry l hl)
    have peerBound : ∀ j : Fin n, ∃ b : Nat, ∀ l > b, ¬ ReplyAt r l j .grant := by
      intro j
      by_cases eq : j = i
      · subst eq
        exact ⟨d, fun l hl => never l (by omega)⟩
      · by_cases ex : ∃ g ≥ d, ReplyAt r g j .grant
        · obtain ⟨g, hgd, hg⟩ := ex
          exact ⟨g, at_most_one_grant_after_horizon fair.1 (Ne.symm eq) hgd hpost hnum hg⟩
        · exact ⟨d, fun l hl hgrant => ex ⟨l, by omega, hgrant⟩⟩
    classical
    choose bound hbound using peerBound
    let M := max d (Finset.univ.sup bound) + 1
    obtain ⟨l, hl, j, t, he⟩ := grants_during_persistent_try (solves n) classes fair returns
      stays M (by omega)
    have hbj : bound j ≤ Finset.univ.sup bound := Finset.le_sup (f := bound) (Finset.mem_univ j)
    exact hbound j l (by omega) ⟨t, he⟩
  · intro s i exiting
    have hpc : (Now r s i).region = .exit := ((path_inv fair.1 s).regionSync i).symm.trans exiting
    exact individual_exit_progress fair.1 pfair hpc

/-- Theorem 10.28 (Lynch §10.7, p. 299), atomic single-writer register model:
for every `n`, the Bakery algorithm solves mutual exclusion and is lockout-free
for every compatible user collection `U` and process-task partition `P`.
This theorem concerns the atomic register semantics. The separate real-time
bound below uses explicit process deadlines and holder-return bounds. -/
theorem theorem_10_28 (n : Nat) :
    Solves (machine n) ∧
    ∀ (U : Collection (signature n)) (P : TaskPartition (closed (machine n) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves n, fun _ _ classes => lemma_10_27 classes⟩

/-! ### Wait-Free Doorway Completion and FIFO After the Doorway -/

/-- Boolean indicator selecting actual locally controlled steps of process `i`. -/
def controlledEvent (r : ClosedRun U) (i : Fin n) (k : Nat) : Bool :=
  match r.events.get? k with
  | some (a, _) => if a.1 = i then processOp a.2 else false
  | none => false

theorem controlledEvent_eq_true_iff (r : ClosedRun U) (i : Fin n) (k : Nat) :
    controlledEvent r i k = true ↔ ∃ a t, r.events.get? k = some (a, t) ∧ Owned i a := by
  unfold controlledEvent Owned
  cases he : r.events.get? k with
  | none => simp
  | some x =>
    rcases x with ⟨a, t⟩
    constructor
    · intro h
      by_cases hi : a.1 = i <;> simp [hi] at h
      exact ⟨a, t, rfl, hi, h⟩
    · rintro ⟨a', t', heq, h1, h2⟩; cases heq; simp [h1, h2]

private theorem rank_succ (keep : Nat → Bool) (m : Nat) :
    Word.rank keep (m + 1) = Word.rank keep m + if keep m then 1 else 0 := rfl

private theorem beginWait_postDoorwayTrying (i : Fin n) (t : Nat) :
    (beginWait i t).postDoorwayTrying := by
  unfold beginWait; cases firstPeer i <;> trivial

private theorem nextWait_postDoorwayTrying (i k : Fin n) (t : Nat) :
    (nextWait i k t).postDoorwayTrying := by
  unfold nextWait; cases nextPeer i k <;> trivial

private theorem doorWeight_pos_region {p : PC n} (hpos : 0 < doorWeight p) :
    p.region = .trying := by
  cases p <;> simp [doorWeight, PC.region] at hpos ⊢

private theorem doorWeight_pos_next {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i}
    (m : LocalMove i ch num p op q) (hpos : 0 < doorWeight p) :
    0 < doorWeight q ∨ q.postDoorwayTrying := by
  cases m with
  | user _ _ => exact .inl hpos
  | writeChoosingTrue => left; unfold beginScan; cases firstPeer i <;> (simp only [doorWeight]; omega)
  | readScanNum k _ _ => left; unfold nextScan; cases nextPeer i k <;> (simp only [doorWeight]; omega)
  | writeNumber _ => left; simp only [doorWeight]; omega
  | writeChoosingFalse t => exact .inr (beginWait_postDoorwayTrying i t)
  | tryEntry | release _ | grant _ | done | readWaitChoosing _ _ _ | readWaitNum _ _ _ | resetNumber _ =>
    simp [doorWeight] at hpos

private theorem doorway_weight_rank_bound {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {b e : Nat} {i : Fin n}
    (hbe : b ≤ e) (hstart : Now r b i = .setChoosing)
    (hno : ∀ k, b ≤ k → k ≤ e → ¬ (Now r k i).postDoorwayTrying) :
    0 < doorWeight (Now r e i) ∧
      doorWeight (Now r e i) + Word.rank (controlledEvent r i) e ≤
        (n + 3) + Word.rank (controlledEvent r i) b := by
  revert hno
  induction hbe with
  | refl =>
    intro _; rw [hstart]
    exact ⟨by simp only [doorWeight]; omega, by simp only [doorWeight]; omega⟩
  | @step m hm ih =>
    intro hno
    obtain ⟨hpos, hle⟩ := ih (fun k hbk hkm => hno k hbk (Nat.le_succ_of_le hkm))
    have hno_next := hno (m + 1) (Nat.le_succ_of_le hm) (Nat.le_refl _)
    cases he : r.events.get? m with
    | none =>
      have hst : Now r (m + 1) i = Now r m i := by simp only [Now, Path.stateAt, he]
      have hrank : Word.rank (controlledEvent r i) (m + 1) = Word.rank (controlledEvent r i) m := by
        rw [rank_succ]; simp [controlledEvent, he]
      rw [hst, hrank]; exact ⟨hpos, hle⟩
    | some x =>
      rcases x with ⟨⟨j, op⟩, t⟩
      have st := run.2 m ⟨j, op⟩ t he
      have hnext : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      by_cases eq : j = i
      · subst eq
        have mv : LocalMove j (choosingAt (r.stateAt m)) (numberAt (r.stateAt m))
            (Now r m j) op (Now r (m + 1) j) := by
          simp only [Now, hnext]; exact step_to_localMove (path_inv run m) st
        have hdesc := doorWeight_desc_move mv (doorWeight_pos_region hpos)
        have hpos' : 0 < doorWeight (Now r (m + 1) j) :=
          Or.elim (doorWeight_pos_next mv hpos) id (fun h => False.elim (hno_next h))
        cases hop : processOp op with
        | false =>
          have hrank : Word.rank (controlledEvent r j) (m + 1) = Word.rank (controlledEvent r j) m := by
            rw [rank_succ]; simp [controlledEvent, he, hop]
          have hle' := hdesc.1
          rw [hrank]; exact ⟨hpos', by simp only [Nat.succ_eq_add_one] at *; omega⟩
        | true =>
          have hlt := hdesc.2 hop (by omega)
          have hrank : Word.rank (controlledEvent r j) (m + 1) = Word.rank (controlledEvent r j) m + 1 := by
            rw [rank_succ]; simp [controlledEvent, he, hop]
          rw [hrank]; exact ⟨hpos', by simp only [Nat.succ_eq_add_one] at *; omega⟩
      · have hst : Now r (m + 1) i = Now r m i := by
          simp only [Now, hnext]; exact (step_frame_other st (Ne.symm eq)).1
        have hrank : Word.rank (controlledEvent r i) (m + 1) = Word.rank (controlledEvent r i) m := by
          rw [rank_succ]; simp [controlledEvent, he, eq]
        rw [hst, hrank]; exact ⟨hpos, hle⟩

/-- While process `i` avoids `postDoorwayTrying` throughout `[b, e]` starting
from `.setChoosing`, it takes fewer than `n + 3` actual locally controlled steps. -/
theorem doorway_steps_lt_of_no_post {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {b e : Nat} {i : Fin n}
    (hbe : b ≤ e) (hstart : Now r b i = .setChoosing)
    (hno : ∀ k, b ≤ k → k ≤ e → ¬ (Now r k i).postDoorwayTrying) :
    Word.rank (controlledEvent r i) e - Word.rank (controlledEvent r i) b < n + 3 := by
  obtain ⟨hpos, hle⟩ := doorway_weight_rank_bound run hbe hstart hno
  omega

/-- Wait-free doorway completion: starting from `.setChoosing` at boundary `b`,
after `n + 3` actual locally controlled steps by `e`, a `postDoorwayTrying`
boundary occurred no later than `e`. -/
theorem doorway_wait_free {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {b e : Nat} {i : Fin n} (hbe : b ≤ e) (hstart : Now r b i = .setChoosing)
    (hsteps : n + 3 ≤ Word.rank (controlledEvent r i) e - Word.rank (controlledEvent r i) b) :
    ∃ k, b ≤ k ∧ k ≤ e ∧ (Now r k i).postDoorwayTrying :=
  Classical.byContradiction fun hno => by
    have hlt := doorway_steps_lt_of_no_post run hbe hstart
      (fun k hbk hke hp => hno ⟨k, hbk, hke, hp⟩)
    omega

private theorem now_step_cases {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (m : Nat) (i : Fin n) :
    Now r (m + 1) i = Now r m i ∨
      ∃ op, LocalMove i (choosingAt (r.stateAt m)) (numberAt (r.stateAt m))
        (Now r m i) op (Now r (m + 1) i) := by
  cases he : r.events.get? m with
  | none => left; simp only [Now, Path.stateAt, he]
  | some x =>
    rcases x with ⟨⟨j, op⟩, t⟩
    have st := run.2 m ⟨j, op⟩ t he
    have hnext : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
    by_cases eq : i = j
    · subst eq
      right; refine ⟨op, ?_⟩
      simp only [Now, hnext]; exact step_to_localMove (path_inv run m) st
    · left; simp only [Now, hnext]; exact (step_frame_other st eq).1

private theorem postDoorwayTrying_ticket_persist_move {i : Fin n}
    {ch : Fin n → Bool} {num : Fin n → Nat} {p q : PC n}
    {op : Op (ports (signature n)) i} (m : LocalMove i ch num p op q)
    (hp : p.postDoorwayTrying) (hq_try : q.region = .trying) :
    q.postDoorwayTrying ∧ q.ticket = p.ticket := by
  cases m with
  | user _ _ => exact ⟨hp, rfl⟩
  | readWaitChoosing k _ _ => cases ch k <;> exact ⟨trivial, rfl⟩
  | readWaitNum k _ t =>
    by_cases hcond : num k = 0 ∨ lexLt t i (num k) k
    · simp only [hcond, ↓reduceIte]; exact ⟨nextWait_postDoorwayTrying i k t, nextWait_ticket i k t⟩
    · simp [hcond, PC.postDoorwayTrying]
  | grant _ => simp [PC.region] at hq_try
  | tryEntry | release _ | done | writeChoosingTrue | readScanNum _ _ _
  | writeNumber _ | writeChoosingFalse _ | resetNumber _ =>
    simp [PC.postDoorwayTrying] at hp

/-- Persistence of `postDoorwayTrying` and published ticket while `i` remains in
the trying region across `[d, l]`. -/
theorem postDoorwayTrying_persist_interval {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {d l : Nat} {i : Fin n}
    (hdl : d ≤ l) (hpost_d : (Now r d i).postDoorwayTrying)
    (htry : ∀ k, d ≤ k → k ≤ l → (Now r k i).region = .trying) :
    (Now r l i).postDoorwayTrying ∧ (Now r l i).ticket = (Now r d i).ticket := by
  revert htry
  induction hdl with
  | refl => intro _; exact ⟨hpost_d, rfl⟩
  | @step m hm ih =>
    intro htry
    obtain ⟨hpost_m, htick_m⟩ := ih (fun k hdk hkm => htry k hdk (Nat.le_succ_of_le hkm))
    rcases now_step_cases run m i with hst | ⟨_, mv⟩
    · rw [hst]; exact ⟨hpost_m, htick_m⟩
    · obtain ⟨hpost', htick'⟩ := postDoorwayTrying_ticket_persist_move mv hpost_m
        (htry (m + 1) (Nat.le_succ_of_le hm) (Nat.le_refl _))
      exact ⟨hpost', htick'.trans htick_m⟩

/-- Propagate `HigherAfter t_i i` for peer `j ≠ i` across `[d, l]` while `i`'s
published number stays fixed at `t_i`. -/
theorem higherAfter_persist_interval {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {d l : Nat} {i j : Fin n} {t_i : Nat}
    (hdl : d ≤ l) (hne : i ≠ j)
    (hnum : ∀ k, d ≤ k → k < l → numberAt (r.stateAt k) i = t_i)
    (ha_d : HigherAfter t_i i (Now r d j)) : HigherAfter t_i i (Now r l j) := by
  revert hnum
  induction hdl with
  | refl => intro _; exact ha_d
  | @step m hm ih =>
    intro hnum
    have ha_m := ih (fun k hdk hkm => hnum k hdk (Nat.lt_succ_of_lt hkm))
    rcases now_step_cases run m j with hst | ⟨_, mv⟩
    · rw [hst]; exact ha_m
    · exact higherAfter_move hne (hnum m hm (Nat.lt_succ_self m)) mv ha_m

/-- FIFO after the doorway: if `i` is `postDoorwayTrying` and `j` is `.rem` at
boundary `d`, and `i` stays in the trying region through `l`, then `j` cannot
emit `grant` at `l`. -/
theorem fifo_after_doorway {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {d l : Nat} {i j : Fin n} (hdl : d ≤ l)
    (hpost_d : (Now r d i).postDoorwayTrying) (hrem_d : Now r d j = .rem)
    (htry : ∀ k, d ≤ k → k ≤ l → (Now r k i).region = .trying) :
    ¬ ReplyAt r l j .grant := by
  have hne : i ≠ j := by intro h; subst h; rw [hrem_d] at hpost_d; exact hpost_d
  have hnum_all : ∀ k, d ≤ k → k ≤ l → numberAt (r.stateAt k) i = (Now r d i).ticket := by
    intro k hdk hkl
    exact ((path_inv run k).numberSync i).trans
      (postDoorwayTrying_persist_interval run hdk hpost_d
        (fun m hdm hmk => htry m hdm (Nat.le_trans hmk hkl))).2
  have hpost_l := postDoorwayTrying_imp_postDoorway
    (postDoorwayTrying_persist_interval run hdl hpost_d htry).1
  have ha_d : HigherAfter (Now r d i).ticket i (Now r d j) := by rw [hrem_d]; trivial
  have ha_l := higherAfter_persist_interval run hdl hne
    (fun k hdk hkl => hnum_all k hdk (Nat.le_of_lt hkl)) ha_d
  exact no_grant_of_higherAfter run hne hpost_l (hnum_all l hdl (Nat.le_refl l)) ha_l

/-! ### Bypass accounting across the doorway boundary -/

-- Lift a local move invariant over a finite execution interval.
private theorem local_interval {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (i : Fin n)
    {a b : Nat} (hab : a ≤ b) {P : PC n → Prop} (start : P (Now r a i))
    (move : ∀ k, a ≤ k → k < b → ∀ op,
      LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
        (Now r k i) op (Now r (k + 1) i) →
      P (Now r k i) → P (Now r (k + 1) i)) :
    P (Now r b i) := by
  have reach : ∀ k, a ≤ k → k ≤ b → P (Now r k i) := by
    intro k hak
    induction hak with
    | refl => exact fun _ => start
    | @step k hak ih =>
      intro hkb
      have prev := ih (by omega)
      rcases now_step_cases run k i with hst | ⟨op, mv⟩
      · rwa [hst]
      · exact move k hak (by omega) op mv prev
  exact reach b hab le_rfl

private theorem postDoorwayTrying_stable {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {a b : Nat} {i : Fin n}
    (hab : a ≤ b) (hp : (Now r a i).postDoorwayTrying)
    (trying : ∀ k, a ≤ k → k ≤ b → (Now r k i).region = .trying) :
    (Now r b i).postDoorwayTrying ∧
      numberAt (r.stateAt b) i = numberAt (r.stateAt a) i := by
  have result := postDoorwayTrying_persist_interval run hab hp trying
  exact ⟨result.1, ((path_inv run b).numberSync i).trans
    (result.2.trans ((path_inv run a).numberSync i).symm)⟩

private theorem doorway_or_post_of_owned_move {i : Fin n} {ch : Fin n → Bool}
    {num : Fin n → Nat} {p q : PC n} {op}
    (mv : LocalMove i ch num p op q) (own : processOp op = true)
    (hp : p.region = .trying) (hq : q.region = .trying) :
    q.choosing = true ∨ q.postDoorwayTrying := by
  cases mv with
  | tryEntry | release _ | done | resetNumber _ => simp [PC.region] at hp
  | user _ _ => simp [processOp] at own
  | grant _ => simp [PC.region] at hq
  | writeChoosingTrue =>
    left
    unfold beginScan
    cases firstPeer i <;> rfl
  | readScanNum _ _ _ =>
    left
    unfold nextScan
    split <;> rfl
  | writeNumber _ => exact .inl rfl
  | writeChoosingFalse _ =>
    right
    unfold beginWait
    split <;> trivial
  | readWaitChoosing k _ _ => right; cases ch k <;> trivial
  | readWaitNum k _ t =>
    right
    split
    · exact nextWait_postDoorwayTrying i k t
    · trivial

private theorem doorway_or_post_move {i : Fin n} {ch : Fin n → Bool}
    {num : Fin n → Nat} {p q : PC n} {op}
    (mv : LocalMove i ch num p op q) (hp : p.choosing = true ∨ p.postDoorwayTrying)
    (hq : q.region = .trying) : q.choosing = true ∨ q.postDoorwayTrying := by
  cases mv with
  | user _ _ => exact hp
  | tryEntry => simp [PC.choosing, PC.postDoorwayTrying] at hp
  | release _ | done | grant _ | resetNumber _ => simp [PC.region] at hq
  | writeChoosingTrue => simp [PC.choosing, PC.postDoorwayTrying] at hp
  | readScanNum _ _ _ =>
    left
    unfold nextScan
    split <;> rfl
  | writeNumber _ => exact .inl rfl
  | writeChoosingFalse _ =>
    right
    unfold beginWait
    split <;> trivial
  | readWaitChoosing k _ _ => right; cases ch k <;> trivial
  | readWaitNum k _ t =>
    right
    split
    · exact nextWait_postDoorwayTrying i k t
    · trivial

private theorem doorway_or_post_after_owned {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {s l : Nat} {i : Fin n}
    (tryingStep : TryingStep r s i) (hsl : s < l)
    (stays : ∀ k, s < k → k ≤ l → At r k i = .trying) :
    (Now r l i).choosing = true ∨ (Now r l i).postDoorwayTrying := by
  obtain ⟨hs, a, t, he, hactor, hown⟩ := tryingStep
  obtain ⟨k, op⟩ := a
  change k = i at hactor
  subst k
  have atTrying (m : Nat) (hm : s < m) (hm' : m ≤ l) :
      (Now r m i).region = .trying :=
    ((path_inv run m).regionSync i).symm.trans (stays m hm hm')
  have hst : r.stateAt (s + 1) = t := by simp [Path.stateAt, he]
  have mv : LocalMove i (choosingAt (r.stateAt s)) (numberAt (r.stateAt s))
      (Now r s i) op (Now r (s + 1) i) := by
    simp only [Now, hst]
    exact step_to_localMove (path_inv run s) (run.2 s ⟨i, op⟩ t he)
  have start := doorway_or_post_of_owned_move mv hown
    (((path_inv run s).regionSync i).symm.trans hs) (atTrying (s + 1) (by omega) (by omega))
  exact local_interval run i (show s + 1 ≤ l by omega)
    (P := fun p => p.choosing = true ∨ p.postDoorwayTrying) start
    (fun k hsk hkl _ mv hp => doorway_or_post_move mv hp
      (atTrying (k + 1) (by omega) (by omega)))

private theorem blocked_by_choosing_move {i j : Fin n} {ch : Fin n → Bool}
    {num : Fin n → Nat} {p q : PC n} {op}
    (hei : ch i = true) (mv : LocalMove j ch num p op q)
    (blocked : InCritOrReset p ∨ ¬ p.watched j i) :
    InCritOrReset q ∨ ¬ q.watched j i := by
  cases mv with
  | user _ _ => exact blocked
  | tryEntry | done | resetNumber _ => exact .inr (by simp [PC.watched])
  | release _ | grant _ => exact .inl trivial
  | writeChoosingTrue => exact .inr (not_watched_beginScan _ _)
  | readScanNum k _ acc => exact .inr (not_watched_nextScan _ _ _ _)
  | writeNumber _ => exact .inr (by simp [PC.watched])
  | writeChoosingFalse t => exact .inr (not_watched_beginWait _ _ _)
  | readWaitChoosing k _ t =>
    right
    have before : ¬ (PC.waitChoosing k t).watched j i :=
      blocked.resolve_left (by simp [InCritOrReset])
    cases hk : ch k with
    | true => simpa [hk] using before
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      intro after
      rcases lt_or_eq_of_le after.1 with hlt | heq
      · exact before ⟨hlt, after.2⟩
      · have eq : i = k := Fin.ext heq
        rw [← eq, hei] at hk
        contradiction
  | readWaitNum k _ t =>
    right
    have before : ¬ (PC.waitNum k t).watched j i :=
      blocked.resolve_left (by simp [InCritOrReset])
    split
    · intro after
      exact before ((watched_nextWait_iff j k t i).mp after)
    · exact before

private theorem no_second_grant_while_choosing {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {g l : Nat} {i j : Fin n}
    (hne : j ≠ i) (hgl : g < l)
    (flags : ∀ k, g < k → k < l → choosingAt (r.stateAt k) i = true)
    (hg : ReplyAt r g j .grant) : ¬ ReplyAt r l j .grant := by
  obtain ⟨t, he⟩ := hg
  obtain ⟨ticket, _, hpost⟩ := (run.2 g ⟨j, .port .output .grant⟩ t he).1.1.1
  change localPC t j = .critical ticket at hpost
  have hstate : r.stateAt (g + 1) = t := by simp [Path.stateAt, he]
  have start : InCritOrReset (Now r (g + 1) j) ∨ ¬ (Now r (g + 1) j).watched j i := by
    left
    rw [Now, hstate, hpost]
    trivial
  have stop := local_interval run j (Nat.succ_le_of_lt hgl)
    (P := fun p => InCritOrReset p ∨ ¬ p.watched j i) start
    (fun k hgk hkl _ mv hk => blocked_by_choosing_move (flags k (by omega) hkl) mv hk)
  rintro ⟨u, hu⟩
  obtain ⟨ticket', hpre, _⟩ := (run.2 l ⟨j, .port .output .grant⟩ u hu).1.1.1
  change Now r l j = .grant ticket' at hpre
  rw [hpre] at stop
  simp [InCritOrReset, PC.watched, hne.symm] at stop

private theorem no_second_grant_after_doorway {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {g l : Nat} {i j : Fin n}
    (hne : j ≠ i) (hgl : g < l)
    (hp : (Now r g i).postDoorwayTrying)
    (trying : ∀ k, g ≤ k → k ≤ l → (Now r k i).region = .trying)
    (hg : ReplyAt r g j .grant) : ¬ ReplyAt r l j .grant := by
  let ticket := numberAt (r.stateAt g) i
  have stable (k : Nat) (hgk : g ≤ k) (hkl : k ≤ l) :
      (Now r k i).postDoorwayTrying ∧ numberAt (r.stateAt k) i = ticket :=
    postDoorwayTrying_stable run hgk hp
      (fun m hgm hmk => trying m hgm (hmk.trans hkl))
  obtain ⟨t, he⟩ := hg
  obtain ⟨peerTicket, _, hpost⟩ := (run.2 g ⟨j, .port .output .grant⟩ t he).1.1.1
  change localPC t j = .critical peerTicket at hpost
  have hstate : r.stateAt (g + 1) = t := by simp [Path.stateAt, he]
  have start : InCritOrReset (Now r (g + 1) j) ∨ HigherAfter ticket i (Now r (g + 1) j) := by
    left
    rw [Now, hstate, hpost]
    trivial
  have stop := local_interval run j (Nat.succ_le_of_lt hgl)
    (P := fun p => InCritOrReset p ∨ HigherAfter ticket i p) start
    (fun k hgk hkl _ mv hk => critOrReset_or_higher_move hne.symm
      (stable k (by omega) (by omega)).2 mv hk)
  rcases stop with hcrit | ht
  · rintro ⟨u, hu⟩
    obtain ⟨ticket', hpre, _⟩ := (run.2 l ⟨j, .port .output .grant⟩ u hu).1.1.1
    change Now r l j = .grant ticket' at hpre
    rw [hpre] at hcrit
    exact hcrit
  · have atEnd := stable l (by omega) le_rfl
    exact no_grant_of_higherAfter run hne.symm
      (postDoorwayTrying_imp_postDoorway atEnd.1) atEnd.2 ht

/-- During the requester's own choosing interval and after its doorway, each
distinct peer can grant at most once in each phase of the same trying episode. -/
theorem bounded_bypass (U : Collection (signature n)) :
    BoundedBypass (machine n) U 2 := by
  intro r run s i step j hne
  let during : Set Nat := {g | g ∈ bypasses r s i j ∧ choosingAt (r.stateAt g) i = true}
  let after : Set Nat := {g | g ∈ bypasses r s i j ∧ (Now r g i).postDoorwayTrying}
  have split : bypasses r s i j ⊆ during ∪ after := by
    intro g hg
    rcases doorway_or_post_after_owned run step hg.1 hg.2.1 with hc | hp
    · exact .inl ⟨hg, ((path_inv run g).choosingSync i).trans hc⟩
    · exact .inr ⟨hg, hp⟩
  have post_not_choosing (k : Nat) (hp : (Now r k i).postDoorwayTrying) :
      choosingAt (r.stateAt k) i = false := by
    rw [(path_inv run k).choosingSync i]
    change (Now r k i).choosing = false
    generalize hh : Now r k i = p at hp ⊢
    cases p <;> simp_all [PC.postDoorwayTrying, PC.choosing]
  have perDuring : ∀ g l : Nat, g ∈ during → l ∈ during → g < l → False := by
    intro g l hg hl hgl
    obtain ⟨hbg, _⟩ := hg
    obtain ⟨hbl, hc⟩ := hl
    obtain ⟨hsg, _, hgrantG⟩ := hbg
    obtain ⟨_, hstay, hgrantL⟩ := hbl
    apply (no_second_grant_while_choosing run hne hgl ?_ hgrantG) hgrantL
    intro k hgk hkl
    have atK := doorway_or_post_after_owned run step (show s < k by omega)
      (fun m hsm hmk => hstay m hsm (hmk.trans hkl.le))
    rcases atK with htrue | hp
    · exact ((path_inv run k).choosingSync i).trans htrue
    · have late := postDoorwayTrying_stable run hkl.le hp
        (fun m hkm hml => ((path_inv run m).regionSync i).symm.trans
          (hstay m (by omega) hml))
      exact False.elim (Bool.noConfusion ((post_not_choosing l late.1).symm.trans hc))
  have perAfter : ∀ g l : Nat, g ∈ after → l ∈ after → g < l → False := by
    intro g l hg hl hgl
    obtain ⟨⟨hsg, _, hgrantG⟩, hpost⟩ := hg
    obtain ⟨⟨_, hstay, hgrantL⟩, _⟩ := hl
    exact no_second_grant_after_doorway run hne hgl hpost
      (fun m hgm hml => ((path_inv run m).regionSync i).symm.trans
        (hstay m (by omega) hml)) hgrantG hgrantL
  have one (S : Set Nat)
      (unique : ∀ g l : Nat, g ∈ S → l ∈ S → g < l → False) :
      S.encard ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    intro g l hg hl
    rcases lt_trichotomy g l with h | h | h
    · exact (unique g l hg hl h).elim
    · exact h
    · exact (unique l g hl hg h).elim
  exact (Set.encard_mono split).trans
    ((Set.encard_union_le during after).trans (by
      change during.encard + after.encard ≤ (2 : ENat)
      rw [show (2 : ENat) = 1 + 1 by decide]
      exact add_le_add (one during perDuring) (one after perAfter)))

/-! A finite inversion of request and first-controlled-step order. -/

private def inversionUsers : Collection (signature 2) where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal _ u v := v = u
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent h := h

private abbrev InversionConfig := Config inversionUsers

private def inversionInitial : InversionConfig :=
  (⟨fun _ => .rem, initReg⟩, fun _ => .remainder)

private def inversionRequest (s : InversionConfig) (i : Fin 2) : InversionConfig :=
  (⟨Function.update s.1.proc i .setChoosing, s.1.heap⟩, Function.update s.2 i .trying)

private theorem inversionRequest_step (s : InversionConfig) (i : Fin 2)
    (h : s.2 i = .remainder) :
    (closed (machine 2) inversionUsers).step s ⟨i, .port .input .tryEntry⟩
      (inversionRequest s i) :=
  ⟨⟨⟨Function.update_self .., rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨h, Function.update_self ..⟩, fun _ ne => Function.update_of_ne ne ..⟩

local instance : DecidableEq (ports (signature 2)).Var :=
  inferInstanceAs (DecidableEq (Reg 2))

private def inversionAccess (s : InversionConfig) {i : Fin 2} {x : Reg 2} (a : Access i x) : InversionConfig :=
  let outcome := a.result (localPC s i) (s.1.heap x)
  (⟨Function.update s.1.proc i outcome.1, Function.update s.1.heap x outcome.2⟩, s.2)

private theorem inversionAccess_step (s : InversionConfig) {i : Fin 2} {x : Reg 2} (a : Access i x)
    (h : a.ready (localPC s i)) :
    (closed (machine 2) inversionUsers).step s ⟨i, .access x a⟩ (inversionAccess s a) :=
  (access_step_iff a).mpr
    ⟨⟨h, Prod.ext (Function.update_self ..) (Function.update_self ..),
      fun _ ne => Function.update_of_ne ne ..⟩,
      fun _ ne => Function.update_of_ne ne .., rfl, fun _ _ => rfl⟩

private def inversionGrant (s : InversionConfig) (i : Fin 2) (t : Nat) : InversionConfig :=
  (⟨Function.update s.1.proc i (.critical t), s.1.heap⟩, Function.update s.2 i .critical)

private theorem inversionGrant_step (s : InversionConfig) (i : Fin 2) (t : Nat)
    (h : localPC s i = .grant t) :
    (closed (machine 2) inversionUsers).step s ⟨i, .port .output .grant⟩
      (inversionGrant s i t) :=
  ⟨⟨⟨⟨t, h, Function.update_self ..⟩, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
    Function.update_self .., fun _ ne => Function.update_of_ne ne ..⟩

/-- The earlier requester performs its first controlled action before the later
request, yet the later requester receives the first grant (Lynch §10.7, p. 300). -/
theorem early_arrival_inversion :
    ∃ r : ClosedRun inversionUsers,
      r.IsExecution (closed (machine 2) inversionUsers) ∧
      (∃ t, r.events.get? 0 = some (⟨0, .port .input .tryEntry⟩, t)) ∧
      (∃ t, r.events.get? 1 =
        some (⟨0, .access (.choosing 0) .writeChoosingTrue⟩, t)) ∧
      (∃ t, r.events.get? 2 = some (⟨1, .port .input .tryEntry⟩, t)) ∧
      (∀ k < 12, ∀ i, ¬ ReplyAt r k i .grant) ∧ ReplyAt r 12 1 .grant ∧
      numberAt (r.stateAt 12) 0 = 2 ∧ numberAt (r.stateAt 12) 1 = 1 := by
  let s0 := inversionInitial
  let s1 := inversionRequest s0 0
  let s2 := inversionAccess s1 (.writeChoosingTrue (i := 0))
  let s3 := inversionRequest s2 1
  let s4 := inversionAccess s3 (.writeChoosingTrue (i := 1))
  let s5 := inversionAccess s4 (.readScanNum (i := 1) 0 (by decide))
  let s6 := inversionAccess s5 (.writeNumber (i := 1))
  let s7 := inversionAccess s6 (.writeChoosingFalse (i := 1))
  let s8 := inversionAccess s7 (.readScanNum (i := 0) 1 (by decide))
  let s9 := inversionAccess s8 (.writeNumber (i := 0))
  let s10 := inversionAccess s9 (.writeChoosingFalse (i := 0))
  let s11 := inversionAccess s10 (.readWaitChoosing (i := 1) 0 (by decide))
  let s12 := inversionAccess s11 (.readWaitNum (i := 1) 0 (by decide))
  let s13 := inversionGrant s12 1 1
  let events : List (MutualExclusion.Label (signature 2) × InversionConfig) :=
    [(⟨0, .port .input .tryEntry⟩, s1),
     (⟨0, .access (.choosing 0) .writeChoosingTrue⟩, s2),
     (⟨1, .port .input .tryEntry⟩, s3),
     (⟨1, .access (.choosing 1) .writeChoosingTrue⟩, s4),
     (⟨1, .access (.number 0) (.readScanNum 0 (by decide))⟩, s5),
     (⟨1, .access (.number 1) .writeNumber⟩, s6),
     (⟨1, .access (.choosing 1) .writeChoosingFalse⟩, s7),
     (⟨0, .access (.number 1) (.readScanNum 1 (by decide))⟩, s8),
     (⟨0, .access (.number 0) .writeNumber⟩, s9),
     (⟨0, .access (.choosing 0) .writeChoosingFalse⟩, s10),
     (⟨1, .access (.choosing 0) (.readWaitChoosing 0 (by decide))⟩, s11),
     (⟨1, .access (.number 0) (.readWaitNum 0 (by decide))⟩, s12),
     (⟨1, .port .output .grant⟩, s13)]
  let r := Path.ofList s0 events
  refine ⟨r, ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩,
    ⟨s1, rfl⟩, ⟨s2, rfl⟩, ⟨s3, rfl⟩, ?_, ⟨s13, rfl⟩, rfl, rfl⟩
  · intro k label target h
    by_cases hk : k < 13
    · have index : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
      rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have he : some _ = some (label, target) := h
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he))
      · exact inversionRequest_step s0 0 rfl
      · exact inversionAccess_step s1 (.writeChoosingTrue (i := 0)) rfl
      · exact inversionRequest_step s2 1 rfl
      · exact inversionAccess_step s3 (.writeChoosingTrue (i := 1)) rfl
      · exact inversionAccess_step s4 (.readScanNum (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s4 1 = .scanNum 0 t
          exact ⟨0, rfl⟩)
      · exact inversionAccess_step s5 (.writeNumber (i := 1)) ⟨0, rfl⟩
      · exact inversionAccess_step s6 (.writeChoosingFalse (i := 1)) ⟨1, rfl⟩
      · exact inversionAccess_step s7 (.readScanNum (i := 0) 1 (by decide)) (by
          change ∃ t, localPC s7 0 = .scanNum 1 t
          exact ⟨0, rfl⟩)
      · exact inversionAccess_step s8 (.writeNumber (i := 0)) ⟨1, rfl⟩
      · exact inversionAccess_step s9 (.writeChoosingFalse (i := 0)) ⟨2, rfl⟩
      · exact inversionAccess_step s10 (.readWaitChoosing (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s10 1 = .waitChoosing 0 t
          exact ⟨1, rfl⟩)
      · exact inversionAccess_step s11 (.readWaitNum (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s11 1 = .waitNum 0 t
          exact ⟨1, rfl⟩)
      · exact inversionGrant_step s12 1 1 rfl
    · have he' : events[k]? = some (label, target) := h
      rw [List.getElem?_eq_none (by change 13 ≤ k; omega)] at he'
      contradiction
  · intro k hk i ⟨t, he⟩
    have index : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (let grant : MutualExclusion.Label (signature 2) := ⟨i, .port .output .grant⟩
       have h : some _ = some (grant, t) := he
       have hop := congrArg Prod.fst (Option.some.inj h)
       change _ = (⟨i, .port .output .grant⟩ : MutualExclusion.Label (signature 2)) at hop
       cases hop)


open scoped NNReal

section Timing
variable {P : TaskPartition (closed (machine n) U)} {r : ClosedRun U}
  {time : Nat → ℝ≥0} {ℓ : Duration}

private theorem ownedLocalMove (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (hit : r.EventAt (Owned i) k) :
    ∃ op, processOp op = true ∧ LocalMove i (choosingAt (r.stateAt k))
      (numberAt (r.stateAt k)) (Now r k i) op (Now r (k+1) i) := by
  obtain ⟨⟨j, op⟩, t, he, eq, own⟩ := hit
  change j = i at eq
  subst j
  have st := run.2 k _ t he
  exact ⟨op, own, by
    simp only [Now, Path.poststate he]
    exact step_to_localMove (path_inv run k) st⟩

private theorem activeNow_stutters (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (active : Active (Now r k i).region)
    (miss : ¬ r.EventAt (Owned i) k) : Now r (k+1) i = Now r k i := by
  cases he : r.events.get? k with
  | none => simp only [Now, Path.stateAt, he]
  | some x =>
    obtain ⟨⟨j, op⟩, t⟩ := x
    have st := run.2 k _ t he
    by_cases eq : i = j
    · subst j
      have mv := step_to_localMove (path_inv run k) st
      have notOwned : processOp op ≠ true := fun h => miss ⟨_, t, he, rfl, h⟩
      change Active (localPC (r.stateAt k) i).region at active
      simp only [Now, Path.poststate he]
      generalize localPC (r.stateAt k) i = p at mv active ⊢
      generalize localPC t i = q at mv ⊢
      cases mv <;> simp_all [Active, PC.region, processOp]
    · simp only [Now, Path.poststate he]
      exact (step_frame_other st eq).1

private theorem firstTimedStep (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) {s : Nat} {i : Fin n}
    (active : Active (Now r s i).region) :
    ∃ k ≥ s, time (k+1) ≤ time s + ℓ.val ∧ (∀ l, s ≤ l → l ≤ k → Now r l i = Now r s i) ∧
      r.EventAt (Owned i) k := by
  have userActive : Active (At r s i) := by
    change Active (regionAt U (r.stateAt s) i)
    rwa [(path_inv run s).regionSync i]
  obtain ⟨j, sj, hit, due⟩ := timing.2 s i userActive
  classical
  let h : ∃ k, s ≤ k ∧ r.EventAt (Owned i) k := ⟨j, sj, hit⟩
  let k := Nat.find h
  have sk : s ≤ k := (Nat.find_spec h).1
  have kj : k ≤ j := Nat.find_min' h ⟨sj, hit⟩
  have const : ∀ l, s ≤ l → l ≤ k → Now r l i = Now r s i := by
    intro l sl
    induction sl with
    | refl => exact fun _ => rfl
    | @step l sl ih =>
      intro lk
      have old := ih (by omega)
      rw [activeNow_stutters run (old ▸ active)
        (fun yes => Nat.find_min h (show l < k by omega) ⟨sl, yes⟩), old]
  exact ⟨k, sk, (timing.1.mono (by omega : k+1 ≤ j+1)).trans due, const,
    (Nat.find_spec h).2⟩

private theorem timedDoorway (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) {s : Nat} {i : Fin n}
    (door : 0 < doorWeight (Now r s i)) :
    ∃ d ≥ s, (Now r d i).postDoorwayTrying ∧
      time d ≤ time s + (doorWeight (Now r s i) : ℝ≥0) * ℓ.val ∧
      ∀ k, s ≤ k → k < d → 0 < doorWeight (Now r k i) := by
  generalize rankEq : doorWeight (Now r s i) = rank at door ⊢
  induction rank using Nat.strong_induction_on generalizing s with
  | ind rank ih =>
    have pos : 0 < doorWeight (Now r s i) := rankEq ▸ door
    obtain ⟨k, sk, deadline, stutter, hit⟩ := firstTimedStep run timing
      (.inl (doorWeight_pos_region pos))
    obtain ⟨op, own, move⟩ := ownedLocalMove run hit
    rw [stutter k sk le_rfl] at move
    have desc := (doorWeight_desc_move move (doorWeight_pos_region pos)).2 own (by omega)
    rcases doorWeight_pos_next move pos with stillDoor | post
    · obtain ⟨d, kd, p, due, before⟩ := ih _ (desc.trans_le rankEq.le) (s := k+1) rfl stillDoor
      refine ⟨d, by omega, p, ?_, ?_⟩
      · have ranks : doorWeight (Now r (k+1) i) + 1 ≤ rank := by omega
        calc
          time d ≤ time (k+1) + (doorWeight (Now r (k+1) i) : ℝ≥0) * ℓ.val := due
          _ ≤ time s + ℓ.val + (doorWeight (Now r (k+1) i) : ℝ≥0) * ℓ.val :=
            add_le_add_left deadline _
          _ = time s + ((doorWeight (Now r (k+1) i) : ℝ≥0) + 1) * ℓ.val := by ring
          _ ≤ _ := by
            have castRanks : (doorWeight (Now r (k+1) i) : ℝ≥0) + 1 ≤ (rank : ℝ≥0) := by
              exact_mod_cast ranks
            gcongr
      · intro l sl ld
        by_cases kl : k+1 ≤ l
        · exact before l kl ld
        · rw [stutter l sl (by omega)]
          exact pos
    · refine ⟨k+1, by omega, post, ?_, ?_⟩
      · have ranks : (1 : ℝ≥0) ≤ (rank : ℝ≥0) := by exact_mod_cast (show 1 ≤ rank by omega)
        refine deadline.trans ?_
        calc
          time s + ℓ.val = time s + 1 * ℓ.val := by simp
          _ ≤ _ := by gcongr
      · intro l sl lk
        rw [stutter l sl (by omega)]
        exact pos

end Timing

/-- A step interval is paid from either a process-deadline budget or a
critical-residence budget, with credits determined by the execution. -/
private theorem chargeClock {time : Nat → ℝ≥0} {stepBound residenceBound : ℝ≥0}
    {steps residences : Nat → Nat} {d g : Nat} (dg : d ≤ g)
    (jump : ∀ k, d ≤ k → k < g →
      ∃ l, k < l ∧ l ≤ g ∧ steps l ≤ steps k ∧ residences l ≤ residences k ∧
        ((steps l < steps k ∧ time l ≤ time k + stepBound) ∨
          (residences l < residences k ∧ time l ≤ time k + residenceBound))) :
    time g ≤ time d + (steps d : ℝ≥0) * stepBound +
      (residences d : ℝ≥0) * residenceBound := by
  have bound (k : Nat) (dk : d ≤ k) (kg : k ≤ g) :
      time g ≤ time k + (steps k : ℝ≥0) * stepBound +
        (residences k : ℝ≥0) * residenceBound := by
    generalize countEq : steps k + residences k = count
    induction count using Nat.strong_induction_on generalizing k with
    | ind count ih =>
      by_cases same : k = g
      · subst k
        exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
      · obtain ⟨l, kl, lg, sl, rl, paid⟩ := jump k dk (lt_of_le_of_ne kg same)
        have less : steps l + residences l < count := by
          rcases paid with ⟨strict, _⟩ | ⟨strict, _⟩ <;> omega
        have boundL := ih _ less l (dk.trans kl.le) lg rfl
        have a : (steps l : ℝ≥0) * stepBound ≤ (steps k : ℝ≥0) * stepBound :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sl) zero_le
        have b : (residences l : ℝ≥0) * residenceBound ≤
            (residences k : ℝ≥0) * residenceBound :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast rl) zero_le
        rcases paid with ⟨strict, due⟩ | ⟨strict, due⟩
        · have booked : ((steps l : ℝ≥0) + 1) * stepBound ≤ (steps k : ℝ≥0) * stepBound :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt strict) zero_le
          have combined :
              time g ≤ time k + ((steps l : ℝ≥0) + 1) * stepBound +
                (residences l : ℝ≥0) * residenceBound := by
            calc
              time g ≤ time l + (steps l : ℝ≥0) * stepBound +
                (residences l : ℝ≥0) * residenceBound := boundL
              _ ≤ time k + stepBound + (steps l : ℝ≥0) * stepBound +
                (residences l : ℝ≥0) * residenceBound :=
                  add_le_add_left (add_le_add_left due _) _
              _ = _ := by ring
          exact combined.trans (add_le_add (add_le_add_right booked _) b)
        · have booked : ((residences l : ℝ≥0) + 1) * residenceBound ≤
            (residences k : ℝ≥0) * residenceBound :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt strict) zero_le
          have combined :
              time g ≤ time k + (steps l : ℝ≥0) * stepBound +
                ((residences l : ℝ≥0) + 1) * residenceBound := by
            calc
              time g ≤ time l + (steps l : ℝ≥0) * stepBound +
                (residences l : ℝ≥0) * residenceBound := boundL
              _ ≤ time k + residenceBound + (steps l : ℝ≥0) * stepBound +
                (residences l : ℝ≥0) * residenceBound :=
                  add_le_add_left (add_le_add_left due _) _
              _ = _ := by ring
          exact combined.trans (add_le_add (add_le_add_right a _) booked)
  exact bound d le_rfl dg

section Timing
variable {P : TaskPartition (closed (machine n) U)} {r : ClosedRun U}
  {time : Nat → ℝ≥0} {ℓ : Duration}

private theorem productiveProcess (run : r.IsExecution (closed (machine n) U))
    {b : Nat} (trying : ∃ i, (Now r b i).region = .trying)
    (noHolder : ∀ j, (Now r b j).region ≠ .critical) :
    ∃ i, Active (Now r b i).region ∧
      ∀ k, (∀ j, Now r k j = Now r b j) → ∀ op,
        processOp op = true →
        LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
          (Now r k i) op (Now r (k+1) i) → Now r (k+1) i ≠ Now r k i := by
  classical
  by_cases door : ∃ i, 0 < doorWeight (Now r b i)
  · obtain ⟨i, h⟩ := door
    refine ⟨i, .inl (doorWeight_pos_region h), ?_⟩
    intro k const op own move same
    have hk : 0 < doorWeight (Now r k i) := by rwa [const i]
    have less := (doorWeight_desc_move move (doorWeight_pos_region hk)).2 own (by omega)
    rw [same] at less
    exact (Nat.lt_irrefl _) less
  by_cases exiting : ∃ i, (Now r b i).region = .exit
  · obtain ⟨i, h⟩ := exiting
    refine ⟨i, .inr h, ?_⟩
    intro k const op own move
    have exit : (Now r k i).region = .exit := (congrArg PC.region (const i)).trans h
    generalize Now r k i = p at move exit ⊢
    generalize Now r (k+1) i = q at move ⊢
    cases move <;> simp_all [PC.region, processOp]
  have kinds (j : Fin n) : Now r b j = .rem ∨ (Now r b j).postDoorwayTrying := by
    specialize noHolder j
    have hn : ¬ (Now r b j).region = .exit := fun h => exiting ⟨j,h⟩
    have hd : ¬ 0 < doorWeight (Now r b j) := fun h => door ⟨j,h⟩
    cases h : Now r b j <;> simp_all [PC.region, PC.postDoorwayTrying, doorWeight]
  obtain ⟨w, wTrying⟩ := trying
  have wPost : (Now r b w).postDoorwayTrying := by
    rcases kinds w with rest | post
    · rw [rest] at wTrying
      cases wTrying
    · exact post
  obtain ⟨i, iPost, minimum⟩ := exists_min_lex
    (P := fun j => (Now r b j).postDoorwayTrying) (fun j => (Now r b j).ticket) ⟨w,wPost⟩
  refine ⟨i, .inl (postDoorwayTrying_imp_trying iPost), ?_⟩
  intro k const op own move
  have post : (Now r k i).postDoorwayTrying := by rwa [const i]
  have free (j : Fin n) (_ : j ≠ i) : choosingAt (r.stateAt k) j = false := by
    rw [(path_inv run k).choosingSync j]
    change (Now r k j).choosing = false
    rw [const j]
    rcases kinds j with rest | postJ
    · rw [rest]
      rfl
    · exact postDoorway_choosing_false (postDoorwayTrying_imp_postDoorway postJ)
  have numbers (j : Fin n) (ne : j ≠ i) : numberAt (r.stateAt k) j = 0 ∨
      lexLt (Now r k i).ticket i (numberAt (r.stateAt k) j) j := by
    rw [(path_inv run k).numberSync j]
    change (Now r k j).ticket = 0 ∨ lexLt (Now r k i).ticket i (Now r k j).ticket j
    rw [const i, const j]
    rcases kinds j with rest | postJ
    · rw [rest]
      exact Or.inl rfl
    · exact Or.inr (minimum j postJ ne)
  by_cases grant : op = .port .output .grant
  · subst op
    generalize Now r k i = p at move ⊢
    generalize Now r (k+1) i = q at move ⊢
    cases move
    simp
  · intro same
    have less := (waitWeight_desc_move move post grant free numbers).2 own
      (waitWeight_pos_of_postDoorwayTrying post)
    rw [same] at less
    exact (Nat.lt_irrefl _) less

private theorem timedPCChange (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) {b : Nat}
    (trying : ∃ i, (Now r b i).region = .trying)
    (noHolder : ∀ j, (Now r b j).region ≠ .critical) :
    ∃ k ≥ b, time (k+1) ≤ time b + ℓ.val ∧ ∃ i, Now r (k+1) i ≠ Now r k i := by
  obtain ⟨i, active, productive⟩ := productiveProcess run trying noHolder
  obtain ⟨k, bk, due, _, hit⟩ := firstTimedStep run timing active
  classical
  by_contra never
  have constant : ∀ l, b ≤ l → l ≤ k+1 → ∀ j, Now r l j = Now r b j := by
    intro l bl
    induction bl with
    | refl => exact fun _ _ => rfl
    | @step l bl ih =>
      intro lk j
      have same : Now r (l+1) j = Now r l j := by
        by_contra changed
        exact never ⟨l, bl, (timing.1.mono lk).trans due, j, changed⟩
      exact same.trans (ih (by omega) j)
  obtain ⟨op, own, move⟩ := ownedLocalMove run hit
  exact productive k (constant k bk (by omega)) op own move
    ((constant (k+1) (by omega) le_rfl i).trans (constant k bk (by omega) i).symm)

end Timing

section Timing
variable {P : TaskPartition (closed (machine n) U)} {r : ClosedRun U}
  {time : Nat → ℝ≥0} {c : Duration}

private theorem moveAt (run : r.IsExecution (closed (machine n) U))
    {s : Nat} {i : Fin n} {op : Op (ports (signature n)) i} {t : Config U}
    (he : r.events.get? s = some (⟨i,op⟩,t)) :
    LocalMove i (choosingAt (r.stateAt s)) (numberAt (r.stateAt s))
      (Now r s i) op (Now r (s+1) i) := by
  simp only [Now, Path.poststate he]
  exact step_to_localMove (path_inv run s) (run.2 s _ t he)

private theorem release_sets_reset (run : r.IsExecution (closed (machine n) U))
    {s : Nat} {i : Fin n} (rel : RequestAt r s i .release) :
    ∃ ticket, Now r s i = .critical ticket ∧ Now r (s+1) i = .reset ticket := by
  obtain ⟨t,he⟩ := rel
  have mv := moveAt run he
  generalize Now r s i = p at mv ⊢
  generalize Now r (s+1) i = q at mv ⊢
  cases mv
  exact ⟨_,rfl,rfl⟩

private theorem newlyCritical (run : r.IsExecution (closed (machine n) U))
    {s : Nat} {i : Fin n} (old : (Now r s i).region ≠ .critical)
    (held : (Now r (s+1) i).region = .critical) : ReplyAt r s i .grant := by
  cases he : r.events.get? s with
  | none => exact (old (by simpa only [Now, Path.stateAt,he] using held)).elim
  | some e =>
    obtain ⟨⟨j,op⟩,t⟩ := e
    by_cases eq : i = j
    · subst j
      have mv := moveAt run he
      generalize Now r s i = p at mv old
      generalize Now r (s+1) i = q at mv held
      cases mv with
      | grant _ => exact ⟨t, he⟩
      | user _ _ => exact (old held).elim
      | tryEntry | release _ | done | writeNumber _ | resetNumber _ => cases held
      | writeChoosingTrue => rw [beginScan_region] at held; cases held
      | readScanNum _ _ _ => rw [nextScan_region] at held; cases held
      | writeChoosingFalse _ => rw [beginWait_region] at held; cases held
      | readWaitChoosing _ _ _ => split at held <;> cases held
      | readWaitNum _ _ _ =>
        split at held
        · rw [nextWait_region] at held
          cases held
        · cases held
    · have frame := (step_frame_other (run.2 s _ t he) eq).1
      simp only [Now,Path.poststate he,frame] at held
      exact (old held).elim

private theorem currentGrant (run : r.IsExecution (closed (machine n) U))
    {s : Nat} {i : Fin n} (held : (Now r s i).region = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∀ k, g < k → k < s → ¬ RequestAt r k i .release := by
  induction s with
  | zero =>
    have init := ((path_inv run 0).regionSync i).symm.trans (U.remainder (run.1.2 i))
    have h : (Now r 0 i).region = .remainder := init
    rw [h] at held
    cases held
  | succ s ih =>
    by_cases old : (Now r s i).region = .critical
    · obtain ⟨g, gs, grant, waiting⟩ := ih old
      refine ⟨g, by omega, grant, ?_⟩
      intro k gk ks h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ks) with lt | rfl
      · exact waiting k gk lt h
      · obtain ⟨t, _, reset⟩ := release_sets_reset run h
        rw [reset] at held
        cases held
    · exact ⟨s, by omega, newlyCritical run old held, fun _ gk ks => by omega⟩

private theorem timedCurrentRelease (run : r.IsExecution (closed (machine n) U))
    (mono : Monotone time) (returns : TimedReturns r time c)
    {s : Nat} {i : Fin n} (held : (Now r s i).region = .critical) :
    ∃ k ≥ s, RequestAt r k i .release ∧ time (k+1) ≤ time s + c.val := by
  obtain ⟨g, gs, grant, waiting⟩ := currentGrant run held
  obtain ⟨k, first, due⟩ := returns g i grant
  refine ⟨k, le_of_not_gt (fun ks => waiting k first.1 ks first.2.1), first.2.1, ?_⟩
  exact due.trans (add_le_add_left (mono (by omega : g+1 ≤ s)) _)

end Timing

section Timing
variable {r : ClosedRun U}

private theorem tryEntryPC (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (entry : RequestAt r k i .tryEntry) :
    Now r k i = .rem ∧ Now r (k+1) i = .setChoosing := by
  obtain ⟨t, he⟩ := entry
  have mv := moveAt run he
  generalize Now r k i = p at mv ⊢
  generalize Now r (k+1) i = q at mv ⊢
  cases mv
  exact ⟨rfl, rfl⟩

private theorem grantPC (run : r.IsExecution (closed (machine n) U))
    {k : Nat} {i : Fin n} (grant : ReplyAt r k i .grant) :
    ∃ t, Now r k i = .grant t ∧ Now r (k+1) i = .critical t := by
  obtain ⟨t, he⟩ := grant
  have mv := moveAt run he
  generalize Now r k i = p at mv ⊢
  generalize Now r (k+1) i = q at mv ⊢
  cases mv
  exact ⟨_,rfl,rfl⟩

private theorem localEventAt (run : r.IsExecution (closed (machine n) U))
    (k : Nat) (i : Fin n) :
    Now r (k+1) i = Now r k i ∨
      ∃ op t, r.events.get? k = some (⟨i,op⟩,t) ∧
        LocalMove i (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
          (Now r k i) op (Now r (k+1) i) := by
  cases he : r.events.get? k with
  | none => left; simp only [Now, Path.stateAt, he]
  | some x =>
    obtain ⟨⟨j,op⟩,t⟩ := x
    by_cases eq : i = j
    · subst j
      exact .inr ⟨op,t,rfl,moveAt run he⟩
    · left
      simp only [Now,Path.poststate he,(step_frame_other (run.2 k _ t he) eq).1]

private theorem tryingUntil (run : r.IsExecution (closed (machine n) U))
    {s e : Nat} {i : Fin n} (se : s ≤ e)
    (begin : (Now r s i).region = .trying)
    (noGrant : ∀ k, s ≤ k → k < e → ¬ ReplyAt r k i .grant) :
    (Now r e i).region = .trying := by
  induction se with
  | refl => exact begin
  | @step k sk ih =>
    have old := ih (fun l sl lk => noGrant l sl (by omega))
    rcases localEventAt run k i with same | ⟨op,t,he,mv⟩
    · rwa [same]
    · have ng : op ≠ .port .output .grant := fun h => noGrant k sk (by omega) ⟨t,h ▸ he⟩
      generalize Now r k i = p at old mv
      generalize Now r (k+1) i = q at mv ⊢
      cases mv with
      | tryEntry | release _ | done | resetNumber _ => cases old
      | grant _ => exact (ng rfl).elim
      | user _ _ => exact old
      | writeChoosingTrue => exact beginScan_region _
      | readScanNum _ _ _ => exact nextScan_region _ _ _
      | writeChoosingFalse _ => exact beginWait_region _ _
      | writeNumber _ => rfl
      | readWaitChoosing _ _ _ => split <;> rfl
      | readWaitNum _ _ _ =>
        split
        · exact nextWait_region _ _ _
        · rfl

private theorem noSecondRequest (run : r.IsExecution (closed (machine n) U))
    {d g a b : Nat} {i j : Fin n}
    (post : (Now r d i).postDoorwayTrying)
    (pending : ∀ k, d ≤ k → k ≤ g → (Now r k i).region = .trying)
    (da : d ≤ a) (ab : a < b) (bg : b ≤ g)
    (first : RequestAt r a j .tryEntry) : ¬ RequestAt r b j .tryEntry := by
  intro second
  have postA := (postDoorwayTrying_persist_interval run da post
    (fun k dk ka => pending k dk (ka.trans (ab.le.trans bg)))).1
  obtain ⟨preA, startA⟩ := tryEntryPC run first
  have still := tryingUntil run (show a+1 ≤ b by omega)
    (show (Now r (a+1) j).region = .trying by rw [startA]; rfl)
    (fun k ak kb => fifo_after_doorway run (show a ≤ k by omega) postA preA
      (fun l al lk => pending l (da.trans al) (lk.trans (kb.le.trans bg))))
  rw [(tryEntryPC run second).1] at still
  cases still

private theorem notCriticalAfterRelease (run : r.IsExecution (closed (machine n) U))
    {d g a b : Nat} {i j : Fin n} (ne : i ≠ j)
    (post : (Now r d i).postDoorwayTrying)
    (pending : ∀ k, d ≤ k → k ≤ g → (Now r k i).region = .trying)
    (da : d ≤ a) (ab : a < b) (bg : b ≤ g)
    (release : RequestAt r a j .release) :
    (Now r b j).region ≠ .critical := by
  let ticket := numberAt (r.stateAt d) i
  have fixed (k : Nat) (dk : d ≤ k) (kg : k ≤ g) :
      numberAt (r.stateAt k) i = ticket :=
    (postDoorwayTrying_stable run dk post (fun l dl lk => pending l dl (lk.trans kg))).2
  let after (p : PC n) := (∃ t, p = .reset t) ∨
    (HigherAfter ticket i p ∧ p.region ≠ .critical)
  obtain ⟨t, _, reset⟩ := release_sets_reset run release
  have afterMove :
      ∀ k, a+1 ≤ k → k < b → ∀ op t,
      r.events.get? k = some (⟨j,op⟩,t) →
      LocalMove j (choosingAt (r.stateAt k)) (numberAt (r.stateAt k))
        (Now r k j) op (Now r (k+1) j) →
      after (Now r k j) → after (Now r (k+1) j) := by
    intro k ak kb op t he mv h
    have dk : d ≤ k := by omega
    have kg : k ≤ g := by omega
    have ticketSame := fixed k dk kg
    rcases h with isReset | ⟨higher, noCrit⟩
    · generalize Now r k j = p at mv isReset
      generalize Now r (k+1) j = q at mv ⊢
      obtain ⟨tn, rfl⟩ := isReset
      cases mv
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨trivial, by simp [PC.region]⟩
    · have hp := (postDoorwayTrying_stable run dk post
        (fun l dl lk => pending l dl (lk.trans kg))).1
      have ng : op ≠ .port .output .grant := fun e =>
        no_grant_of_higherAfter run ne (postDoorwayTrying_imp_postDoorway hp)
          ticketSame higher ⟨t,e ▸ he⟩
      refine .inr ⟨higherAfter_move ne ticketSame mv higher, ?_⟩
      intro crit
      exact ng (by
        obtain ⟨u, grantEvent⟩ := newlyCritical run noCrit crit
        rw [he] at grantEvent
        have same := congrArg Prod.fst (Option.some.inj grantEvent)
        simpa using same)
  have invariant (k : Nat) (ak : a+1 ≤ k) (kb : k ≤ b) : after (Now r k j) := by
    induction ak with
    | refl => exact .inl ⟨t, reset⟩
    | @step l al ih =>
      obtain same | ⟨op,s,he,mv⟩ := localEventAt run l j
      · rw [same]
        exact ih (by omega)
      · exact afterMove l al (by omega) op s he mv (ih (by omega))
  rcases invariant b (by omega) le_rfl with ⟨u, e⟩ | ⟨_, nc⟩
  · rw [e]
    simp [PC.region]
  · exact nc

end Timing

/-- Remaining transitions within one entry/exit cycle. Failed polling reads
leave the rank unchanged. Request inputs are charged to a separate credit. -/
private def episodeCredits : PC n → Nat
  | .rem => 0
  | .done => 1
  | .reset _ => 2
  | .critical _ => 3
  | .grant _ => 4
  | .waitNum k _ => 2 * (n - k.val) + 3
  | .waitChoosing k _ => 2 * (n - k.val) + 4
  | .clearChoosing _ => 2 * n + 5
  | .writeNum _ => 2 * n + 6
  | .scanNum k _ => (n - k.val) + 2 * n + 6
  | .setChoosing => 3 * n + 7

private theorem episodeCredits_bound (p : PC n) : episodeCredits p ≤ 3 * n + 7 := by
  cases p <;> simp only [episodeCredits] <;> omega

private theorem episodeCredits_pos {p : PC n} (h : p.region = .trying) : 0 < episodeCredits p := by
  cases p <;> simp_all [episodeCredits,PC.region]

private theorem episodeCredits_lt_of_move_ne {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i}
    (m : LocalMove i ch num p op q) (hne : q ≠ p)
    (hnt : op ≠ .port .input .tryEntry) :
    episodeCredits q < episodeCredits p := by
  cases m with
  | tryEntry => exact (hnt rfl).elim
  | user _ _ => exact (hne rfl).elim
  | release _ | grant _ | done | writeNumber _ | resetNumber _ =>
    simp only [episodeCredits]; omega
  | writeChoosingTrue =>
    unfold beginScan
    cases firstPeer i with
    | none => simp only [episodeCredits]; omega
    | some k => simp only [episodeCredits]; omega
  | readScanNum k _ acc =>
    have hk := k.isLt
    unfold nextScan
    cases h : nextPeer i k with
    | none => simp only [episodeCredits]; omega
    | some k' =>
      have hge := findPeer_ge h
      have hk' := k'.isLt
      simp only [episodeCredits]; omega
  | writeChoosingFalse tk =>
    unfold beginWait
    cases firstPeer i with
    | none => simp only [episodeCredits]; omega
    | some k => simp only [episodeCredits]; omega
  | readWaitChoosing k _ tk =>
    cases hch : ch k with
    | true => simp [hch] at hne
    | false => simp only [Bool.false_eq_true, ↓reduceIte, episodeCredits]; omega
  | readWaitNum k _ tk =>
    by_cases hcond : num k = 0 ∨ lexLt tk i (num k) k
    · simp only [hcond, ↓reduceIte]
      have hk := k.isLt
      unfold nextWait
      cases h : nextPeer i k with
      | none => simp only [episodeCredits]; omega
      | some k' =>
        have hge := findPeer_ge h
        have hk' := k'.isLt
        simp only [episodeCredits]; omega
    · simp [hcond] at hne

private theorem episodeCredits_drop {i : Fin n} {ch : Fin n → Bool} {num : Fin n → Nat}
    {p q : PC n} {op : Op (ports (signature n)) i}
    (move : LocalMove i ch num p op q) (notRequest : op ≠ .port .input .tryEntry) :
    episodeCredits q ≤ episodeCredits p ∧ (q ≠ p → episodeCredits q < episodeCredits p) := by
  have smaller := fun h => episodeCredits_lt_of_move_ne move h notRequest
  refine ⟨?_,smaller⟩
  by_cases same : q = p
  · rw [same]
  · exact (smaller same).le

private def OccurredBy (event : Nat → Prop) (d k : Nat) : Prop :=
  ∃ l, d ≤ l ∧ l < k ∧ event l

private noncomputable def requestCredit (r : ClosedRun U) (d k : Nat) (j : Fin n) : Nat := by
  classical
  exact if OccurredBy (fun l => RequestAt r l j .tryEntry) d k then 0 else 3*n+8

private noncomputable def stepCredit (r : ClosedRun U) (d k : Nat) : Nat :=
  ∑ j : Fin n, (episodeCredits (Now r k j) + requestCredit r d k j)

private noncomputable def residenceCredit (r : ClosedRun U) (d k : Nat) (i : Fin n) : Nat := by
  classical
  exact ((Finset.univ.erase i).filter
    (fun j => ¬ OccurredBy (fun l => RequestAt r l j .release) d k)).card

private theorem requestCredit_mono {r : ClosedRun U} {d k l : Nat} {j : Fin n}
    (kl : k ≤ l) : requestCredit r d l j ≤ requestCredit r d k j := by
  classical
  unfold requestCredit
  split_ifs with lateL lateK lateK
  · exact le_rfl
  · exact Nat.zero_le _
  · obtain ⟨q,dq,qk,request⟩ := lateK
    exact (lateL ⟨q,dq,qk.trans_le kl,request⟩).elim
  · exact le_rfl

private theorem residenceCredit_mono {r : ClosedRun U} {d k l : Nat} {i : Fin n}
    (kl : k ≤ l) : residenceCredit r d l i ≤ residenceCredit r d k i := by
  classical
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, fun ⟨q,dq,qk,rel⟩ => hj.2 ⟨q,dq,qk.trans_le kl,rel⟩⟩

private theorem residenceCredit_drop {r : ClosedRun U} {d k l : Nat} {i j : Fin n}
    (kl : k ≤ l) (ne : j ≠ i)
    (fresh : ¬ OccurredBy (fun s => RequestAt r s j .release) d k)
    (spent : OccurredBy (fun s => RequestAt r s j .release) d l) :
    residenceCredit r d l i < residenceCredit r d k i := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun ⟨q,dq,qk,rel⟩ => hx.2 ⟨q,dq,qk.trans_le kl,rel⟩⟩
  · intro eq
    have mem : j ∈ (Finset.univ.erase i).filter
        (fun j => ¬ OccurredBy (fun s => RequestAt r s j .release) d k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩,fresh⟩
    rw [← eq] at mem
    exact (Finset.mem_filter.mp mem).2 spent

private theorem residenceCredit_bound {r : ClosedRun U} {d k : Nat} {i : Fin n} :
    residenceCredit r d k i ≤ n - 1 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])

private theorem stepCredit_bound {r : ClosedRun U} {d k : Nat} :
    stepCredit r d k ≤ n*(6*n+15) := by
  classical
  have each (j : Fin n) :
      episodeCredits (Now r k j) + requestCredit r d k j ≤ 6*n+15 := by
    have h := episodeCredits_bound (Now r k j)
    unfold requestCredit
    split <;> omega
  unfold stepCredit
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)

private theorem stepCredit_step {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {d k : Nat} (dk : d ≤ k)
    (once : ∀ j, RequestAt r k j .tryEntry →
      ¬ OccurredBy (fun l => RequestAt r l j .tryEntry) d k) :
    stepCredit r d (k+1) ≤ stepCredit r d k ∧
      ((∃ j, Now r (k+1) j ≠ Now r k j) → stepCredit r d (k+1) < stepCredit r d k) := by
  classical
  let w := fun l (j : Fin n) => episodeCredits (Now r l j) + requestCredit r d l j
  have pointwise (j : Fin n) : w (k+1) j ≤ w k j ∧
      (Now r (k+1) j ≠ Now r k j → w (k+1) j < w k j) := by
    have mono := requestCredit_mono (r := r) (d := d) (j := j) (Nat.le_succ k)
    rcases localEventAt run k j with same | ⟨op,t,he,move⟩
    · exact ⟨by simpa only [w,same] using Nat.add_le_add_left mono _, fun ne => (ne same).elim⟩
    by_cases request : op = .port .input .tryEntry
    · subst op
      have input : RequestAt r k j .tryEntry := ⟨t,he⟩
      have used : OccurredBy (fun l => RequestAt r l j .tryEntry) d (k+1) :=
        ⟨k,dk,by omega,input⟩
      have fresh := once j input
      have bound := episodeCredits_bound (Now r (k+1) j)
      have strict : w (k+1) j < w k j := by
        simp only [w,requestCredit,used,fresh,ite_true,ite_false]
        omega
      exact ⟨strict.le, fun _ => strict⟩
    · obtain ⟨le,lt⟩ := episodeCredits_drop move request
      exact ⟨Nat.add_le_add le mono, fun changed => Nat.add_lt_add_of_lt_of_le (lt changed) mono⟩
  refine ⟨Finset.sum_le_sum (fun j _ => (pointwise j).1), ?_⟩
  rintro ⟨j,changed⟩
  exact Finset.sum_lt_sum (fun i _ => (pointwise i).1)
    ⟨j,Finset.mem_univ j,(pointwise j).2 changed⟩

section Timing
variable {P : TaskPartition (closed (machine n) U)} {r : ClosedRun U}
  {time : Nat → ℝ≥0} {ℓ c : Duration}

private theorem timedPostDoorway (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) (returns : TimedReturns r time c)
    {d g : Nat} {i : Fin n} (dg : d ≤ g) (post : (Now r d i).postDoorwayTrying)
    (pending : ∀ k, d ≤ k → k ≤ g → (Now r k i).region = .trying) :
    time (g+1) ≤ time d + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val := by
  classical
  let last := g+1
  let steps k := if k = last then 0 else stepCredit r d k
  let residences k := if k = last then 0 else residenceCredit r d k i
  have stepDown (k : Nat) (dk : d ≤ k) (kg : k ≤ g) :=
    stepCredit_step run dk (fun j entry ⟨a,da,ak,old⟩ => by
      by_cases eq : i = j
      · subst j
        have trying := pending k dk kg
        rw [(tryEntryPC run entry).1] at trying
        cases trying
      · exact noSecondRequest run post pending da ak kg old entry)
  have rawMono {k l : Nat} (dk : d ≤ k) (kl : k ≤ l) (lg : l ≤ last) :
      stepCredit r d l ≤ stepCredit r d k := by
    induction kl with
    | refl => exact le_rfl
    | @step l kl ih =>
      exact (stepDown l (dk.trans kl) (by omega)).1.trans (ih (by omega))
  have stepMono {k l : Nat} (dk : d ≤ k) (kl : k ≤ l) (lg : l ≤ last) :
      steps l ≤ steps k := by
    by_cases endL : l = last
    · simp [steps,endL]
    · have endK : k ≠ last := by omega
      simpa [steps,endL,endK] using rawMono dk kl lg
  have resMono {k l : Nat} (kl : k ≤ l) (lg : l ≤ last) :
      residences l ≤ residences k := by
    by_cases endL : l = last
    · simp [residences,endL]
    · have endK : k ≠ last := by omega
      simpa [residences,endL,endK] using
        (residenceCredit_mono (r := r) (d := d) (i := i) kl)
  have stepsPositive {k : Nat} (dk : d ≤ k) (kg : k < last) : 0 < steps k := by
    have pos := episodeCredits_pos (pending k dk (by omega))
    have h := Finset.single_le_sum (f := fun j =>
      episodeCredits (Now r k j) + requestCredit r d k j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [steps,Nat.ne_of_lt kg, ite_false, stepCredit]
    omega
  have jump (k : Nat) (dk : d ≤ k) (kg : k < last) :
      ∃ l, k < l ∧ l ≤ last ∧ steps l ≤ steps k ∧ residences l ≤ residences k ∧
        ((steps l < steps k ∧ time l ≤ time k + ℓ.val) ∨
          (residences l < residences k ∧ time l ≤ time k + c.val)) := by
    by_cases holder : ∃ j, (Now r k j).region = .critical
    · obtain ⟨j, critical⟩ := holder
      have ne : j ≠ i := by
        intro eq
        subst j
        have tr := pending k dk (by omega)
        rw [critical] at tr
        cases tr
      have fresh : ¬ OccurredBy (fun l => RequestAt r l j .release) d k := by
        rintro ⟨a,da,ak,release⟩
        exact notCriticalAfterRelease run ne.symm post pending da ak (by omega) release critical
      obtain ⟨q,kq,release,due⟩ := timedCurrentRelease run timing.1.mono returns critical
      let l := min (q+1) last
      have kl : k < l := by dsimp [l]; omega
      have lg : l ≤ last := min_le_right ..
      refine ⟨l,kl,lg,stepMono dk kl.le lg,resMono kl.le lg,.inr ⟨?_,?_⟩⟩
      · have h := residenceCredit_drop (r := r) (d := d) (i := i) (j := j)
          (show k ≤ q+1 by omega) ne fresh ⟨q,dk.trans kq,by omega,release⟩
        by_cases stop : last ≤ q+1
        · have endL : l = last := min_eq_right stop
          simp [residences,endL, Nat.ne_of_lt kg]
          omega
        · have lq : l = q+1 := min_eq_left (by omega)
          simpa [residences,lq,Nat.ne_of_lt kg,show q+1 ≠ last by omega] using h
      · exact (timing.1.mono (min_le_left ..)).trans due
    · obtain ⟨q,kq,due,changed⟩ := timedPCChange run timing
        ⟨i,pending k dk (by omega)⟩ (fun j h => holder ⟨j,h⟩)
      let l := min (q+1) last
      have kl : k < l := by dsimp [l]; omega
      have lg : l ≤ last := min_le_right ..
      refine ⟨l,kl,lg,stepMono dk kl.le lg,resMono kl.le lg,.inl ⟨?_,?_⟩⟩
      · by_cases stop : last ≤ q+1
        · have endL : l = last := min_eq_right stop
          simpa [steps,endL,Nat.ne_of_lt kg] using stepsPositive dk kg
        · have lq : l = q+1 := min_eq_left (by omega)
          have down := (stepDown q (dk.trans kq) (by omega)).2 changed
          have before := rawMono dk kq (by omega)
          simpa [steps,lq,Nat.ne_of_lt kg,show q+1 ≠ last by omega] using down.trans_le before
      · exact (timing.1.mono (min_le_left ..)).trans due
  have bound := chargeClock (d := d) (g := last) (show d ≤ last by omega) jump
  have stepBound : (steps d : ℝ≥0) ≤ (n*(6*n+15) : Nat) := by
    simp only [steps,show d ≠ last by omega,ite_false]
    exact_mod_cast (stepCredit_bound (r := r) (d := d) (k := d))
  have resBound : (residences d : ℝ≥0) ≤ (n-1 : Nat) := by
    simp only [residences,show d ≠ last by omega,ite_false]
    exact_mod_cast (residenceCredit_bound (r := r) (d := d) (k := d) (i := i))
  refine bound.trans ?_
  gcongr

/-- Lynch §10.7, p. 299 (complexity analysis and Exercise 10.27). The first
grant to the original requester occurs within `(n-1)c + 25n²ℓ` of its request
for the atomic single-writer Bakery machine. -/
theorem trying_time_bound (n : Nat) (U : Collection (signature n))
    (ℓ c : Duration) :
    TryingTimeBound (tasks (machine n) U) ℓ c
      ((25 : ℝ≥0) * (n : ℝ≥0)^2 * ℓ.val + (n-1 : Nat) * c.val) := by
  intro r fair time timing returns k i request
  let s := k+1
  have starts : Now r s i = .setChoosing := (tryEntryPC fair.1 request).2
  have active : At r s i = .trying := by
    change regionAt U (r.stateAt s) i = .trying
    rw [(path_inv fair.1 s).regionSync i]
    change (Now r s i).region = .trying
    rw [starts]
    rfl
  have comingBack : HoldersReturn r := by
    intro b j holding
    change regionAt U (r.stateAt b) j = .critical at holding
    rw [(path_inv fair.1 b).regionSync j] at holding
    obtain ⟨q,bq,ret,_⟩ := timedCurrentRelease fair.1 timing.1.mono returns holding
    exact ⟨q,bq,ret⟩
  obtain ⟨j,sj,serves⟩ :=
    ((lemma_10_27 (tasks_process (machine n) U) r fair).1 comingBack) s i active
  classical
  let ex : ∃ q, s ≤ q ∧ ReplyAt r q i .grant := ⟨j,sj,serves⟩
  let g := Nat.find ex
  have first : FirstFrom (fun q => ReplyAt r q i .grant) s g :=
    ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun q sq qg hit => Nat.find_min ex qg ⟨sq,hit⟩⟩
  have startDoor : 0 < doorWeight (Now r s i) := by rw [starts]; simp [doorWeight]
  obtain ⟨d,sd,post,doorDue,before⟩ := timedDoorway fair.1 timing startDoor
  have dg : d ≤ g := by
    by_contra late
    obtain ⟨t, pc,_⟩ := grantPC fair.1 first.2.1
    have hd := before g first.1 (by omega)
    rw [pc] at hd
    simp [doorWeight] at hd
  have halt := timedPostDoorway fair.1 timing returns dg post
    (fun l dl lg => tryingUntil fair.1 (sd.trans dl) (by rw [starts]; rfl)
      (fun h sh hl => first.2.2 h sh (hl.trans_le lg)))
  refine ⟨g,first,?_⟩
  have npos : 1 ≤ n := by have := i.isLt; omega
  have nleSq : n ≤ n*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n npos
  have coefficient : (n+3) + n*(6*n+15) ≤ 25*n^2 := by nlinarith
  have realCoefficient :
      ((n+3 : Nat) : ℝ≥0) + (n*(6*n+15) : Nat) ≤ 25 * (n : ℝ≥0)^2 := by
    exact_mod_cast coefficient
  rw [starts] at doorDue
  simp only [doorWeight] at doorDue
  calc
    time (g+1) ≤ time d + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val := halt
    _ ≤ time s + (n+3 : Nat) * ℓ.val + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val :=
      add_le_add_left (add_le_add_left doorDue _) _
    _ = time s + (((n+3 : Nat) : ℝ≥0) + (n*(6*n+15) : Nat)) * ℓ.val + (n-1 : Nat) * c.val := by
      push_cast
      ring
    _ ≤ _ := by
      rw [← add_assoc]
      gcongr

end Timing
end DistributedAlgorithms.MutualExclusion.Bakery
