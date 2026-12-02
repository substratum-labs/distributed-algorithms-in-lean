import DistributedAlgorithms.SharedMemory.LocalReplay
import DistributedAlgorithms.IOA.FairExtension

/-! Lynch, *Distributed Algorithms* (1996), §§10.1–10.2, pp. 264–265.
The Chapter 9 algorithm effect is shared by all choices of users. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

inductive Region where
  | remainder | trying | critical | exit
  deriving DecidableEq

inductive Request where
  | tryEntry | release

inductive Reply where
  | grant | done

def Request.source : Request → Region
  | .tryEntry => .remainder
  | .release => .critical

def Request.target : Request → Region
  | .tryEntry => .trying
  | .release => .exit

def Reply.source : Reply → Region
  | .grant => .trying
  | .done => .exit

def Reply.target : Reply → Region
  | .grant => .critical
  | .done => .remainder

/-- Specialize the two port alphabets while retaining dependent Chapter 9 primitives. -/
def ports {n} (M : Signature n) : Signature n :=
  { M with Port := fun _ d => match d with | .input => Request | .output => Reply }

variable {n : Nat} {M : Signature n}

abbrev Label (M : Signature n) := Action (ports M)
abbrev Machine (M : Signature n) := Rules (ports M)

structure Collection (M : Signature n) where
  User : Fin n → Type
  region : {i : Fin n} → User i → Region
  start : {i : Fin n} → User i → Prop
  init : ∀ i, ∃ u : User i, start u
  remainder : ∀ {i} {u : User i}, start u → region u = .remainder
  send : {i : Fin n} → Request → User i → User i → Prop
  receive : {i : Fin n} → Reply → User i → User i → Prop
  internal : {i : Fin n} → M.Private i → User i → User i → Prop
  receptive : ∀ {i} (b : Reply) (u : User i), ∃ v, receive b u v
  sends : ∀ {i b} {u v : User i}, send b u v → region u = b.source ∧ region v = b.target
  receives : ∀ {i b} {u v : User i}, receive b u v → region v = b.target
  silent : ∀ {i} {a : M.Private i} {u v}, internal a u v → region v = region u

abbrev Config (U : Collection M) := SystemState (ports M) × ((i : Fin n) → U.User i)

def regionAt (U : Collection M) (s : Config U) (i : Fin n) := U.region (s.2 i)

def interaction (U : Collection M) {i} : Op (ports M) i → U.User i → U.User i → Prop
  | .port .input b => U.send b
  | .port .output b => U.receive b
  | .user a => U.internal a
  | .internal _ | .access .. => fun u v => v = u

/-- The expanded synchronous product. Each user sees only its own interface. -/
def closed (A : Machine M) (U : Collection M) : Automaton (Config U) (Label M) where
  role a := combinedRole (systemRole a) (usersRole a)
  initial s := (system A).initial s.1 ∧ ∀ i, U.start (s.2 i)
  initialized := by
    obtain ⟨s, hs⟩ := (system A).initialized
    obtain ⟨u, hu⟩ := Classical.skolem.mp U.init
    exact ⟨(s,u), hs, hu⟩
  step s a t := systemEffect A s.1 a t.1 ∧ interaction U a.2 (s.2 a.1) (t.2 a.1) ∧
    ∀ j, j ≠ a.1 → t.2 j = s.2 j
  step_labeled := by
    rintro _ ⟨i, op⟩ _ _
    cases op with
    | port d b => cases d <;> simp [systemRole, usersRole, combinedRole]
    | _ => simp [systemRole, usersRole, combinedRole]
  input_enabled := by
    rintro _ ⟨i, op⟩ h
    cases op with
    | port d b => cases d <;> cases h
    | _ => cases h

def processOp {i} : Op (ports M) i → Bool
  | .port .output _ | .internal _ | .access .. => true
  | _ => false

def Owned (i : Fin n) (a : Label M) := a.1 = i ∧ processOp a.2 = true

def Active (r : Region) := r = .trying ∨ r = .exit

def Enabled (A : Machine M) (U : Collection M) (s : Config U) (i : Fin n) :=
  ∃ a t, Owned i a ∧ (closed A U).step s a t

/-- Primitive readiness predicates omit the heap even though an access outcome reads it. -/
def locallyReady (A : Machine M) {i} (p : M.Proc i) : Op (ports M) i → Prop
  | .port .output b => ∃ q, A.port (d := .output) b p q
  | .internal a => ∃ q, A.localStep a p q
  | .access _ a => A.ready a p
  | _ => False

theorem enabled_iff_local (A : Machine M) (U : Collection M) (s : Config U) (i) :
    Enabled A U s i ↔ ∃ op, locallyReady A (s.1.proc i) op := by
  classical
  constructor
  · rintro ⟨⟨j, op⟩, t, ⟨rfl, owned⟩, sys, _⟩
    refine ⟨op, ?_⟩
    cases op with
    | port d b => cases d with
      | input => cases owned
      | output => exact ⟨_, sys.1.1⟩
    | internal a => exact ⟨_, sys.1.1⟩
    | access x a => exact sys.1.1
    | user a => cases owned
  · rintro ⟨op, ready⟩
    cases op with
    | port d b => cases d with
      | input => exact ready.elim
      | output =>
        obtain ⟨q, hq⟩ := ready
        obtain ⟨v, hv⟩ := U.receptive b (s.2 i)
        refine ⟨⟨i,.port .output b⟩, (⟨Function.update s.1.proc i q,s.1.heap⟩,
          Function.update s.2 i v), ⟨rfl,rfl⟩, ⟨⟨?_,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
          ?_, fun _ ne => Function.update_of_ne ne ..⟩
        · simpa using hq
        · simpa [interaction] using hv
    | internal a =>
      obtain ⟨q,hq⟩ := ready
      exact ⟨⟨i,.internal a⟩, (⟨Function.update s.1.proc i q,s.1.heap⟩,s.2),
        ⟨rfl,rfl⟩, ⟨⟨by simpa using hq,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
        rfl, fun _ _ => rfl⟩
    | access x a =>
      obtain ⟨q,w,hw⟩ := A.accessTotal a _ ready (s.1.heap x)
      exact ⟨⟨i,.access x a⟩, (⟨Function.update s.1.proc i q, Function.update s.1.heap x w⟩,s.2),
        ⟨rfl,rfl⟩, ⟨⟨ready,by simpa using hw,fun _ ne => Function.update_of_ne ne ..⟩,
          fun _ ne => Function.update_of_ne ne ..⟩,rfl,fun _ _ => rfl⟩
    | user a => exact ready.elim

def Reachable (A : Machine M) (U : Collection M) (s : Config U) :=
  ∃ z as, InitialExecution (closed A U) z as s

def At {U : Collection M} (r : Path (Config U) (Label M)) (k : Nat) (i : Fin n) :=
  regionAt U (r.stateAt k) i

def Emits {U : Collection M} (r : Path (Config U) (Label M)) (k : Nat) (b : Reply) :=
  ∃ i t, r.events.get? k = some (⟨i,.port .output b⟩,t)

/-- User classes may subdivide the actions of one user. Each process gets one entire class. -/
structure ProcessTasks {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop where
  process : ∀ i, ∃ c, ∀ a, P.member c a ↔ Owned i a
  sameOwner : ∀ {c a b}, P.member c a → P.member c b → a.1 = b.1

structure Solves (A : Machine M) : Prop where
  mutex : ∀ U s, Reachable A U s → ∀ i j, regionAt U s i = .critical →
    regionAt U s j = .critical → i = j
  wellFormed : ∀ U s, Reachable A U s → ∀ i b t,
    (closed A U).step s ⟨i,.port .output b⟩ t → regionAt U s i = b.source
  quiescent : ∀ U s, Reachable A U s → ∀ i, ¬ Active (regionAt U s i) → ¬ Enabled A U s i
  entryProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ∀ r, r.IsFairExecution P →
    ∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
    ∃ l ≥ k, Emits r l .grant
  exitProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ∀ r, r.IsFairExecution P →
    ∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done

end DistributedAlgorithms.MutualExclusion
