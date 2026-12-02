import DistributedAlgorithms.MutualExclusion.Model
import Mathlib.Data.Fintype.Card

/-! Lynch §§10.3.1–3, pp. 265–274. The literal automaton and the vacuous
loop in the pseudocode differ for one participant. The flag and scanned set
are stored by their sole writer. The local state below encodes their values:
the two arrivals at set1 carry different old flag values, and the completed
scan is full until reset. A stored testFlag argument survives intervening
turn writes. -/
namespace DistributedAlgorithms.MutualExclusion.Dijkstra

open IOA

inductive Convention | literal | vacuous deriving DecidableEq
inductive Flag | zero | one | two deriving DecidableEq
inductive PC (n : Nat)
  | remainder | set1 (retry : Bool) | testTurn | testFlag (cached : Fin n)
  | setTurn | set2 | check (seen : Finset (Fin n)) | leaveTry | critical | reset | leaveExit
  deriving DecidableEq

variable {n : Nat}
def PC.flag : PC n → Flag
  | .remainder | .set1 false | .leaveExit => .zero
  | .set1 true | .check _ | .leaveTry | .critical | .reset => .two
  | _ => .one

def PC.seen : PC n → Finset (Fin n)
  | .check s => s
  | .leaveTry | .critical | .reset => Finset.univ
  | _ => ∅

def PC.region : PC n → Region
  | .remainder => .remainder
  | .critical => .critical
  | .reset | .leaveExit => .exit
  | _ => .trying

inductive Event (n : Nat)
  | input (b : Request) | output (b : Reply)
  | writeFlag (v : Flag) | readTurn | readFlag (j : Fin n) | writeTurn
  | userPrivate

def Event.localTask : Event n → Prop
  | .input _ | .userPrivate => False
  | _ => True

structure State (n : Nat) where
  turn : Fin n
  pc : Fin n → PC n

def initial (owner : Fin n) : State n := ⟨owner, fun _ => .remainder⟩

def beginScan (c : Convention) (i : Fin n) : PC n :=
  if c = .vacuous ∧ n = 1 then .leaveTry else .check {i}

/-- One atomic action with its actor, old register values and resulting turn.
A write to turn goes directly to set2. A failed scan drops the entire set. -/
inductive Move (c : Convention) (i owner : Fin n) (flag : Fin n → Flag) :
    PC n → Event n → PC n → Fin n → Prop
  | user (p) : Move c i owner flag p .userPrivate p owner
  | request : Move c i owner flag .remainder (.input .tryEntry) (.set1 false) owner
  | raise (b) : Move c i owner flag (.set1 b) (.writeFlag .one) .testTurn owner
  | mine (h : owner = i) : Move c i owner flag .testTurn .readTurn .set2 owner
  | other (h : owner ≠ i) : Move c i owner flag .testTurn .readTurn (.testFlag owner) owner
  | free (j) (h : flag j = .zero) :
      Move c i owner flag (.testFlag j) (.readFlag j) .setTurn owner
  | busy (j) (h : flag j ≠ .zero) :
      Move c i owner flag (.testFlag j) (.readFlag j) .testTurn owner
  | claim : Move c i owner flag .setTurn .writeTurn .set2 i
  | announce : Move c i owner flag .set2 (.writeFlag .two) (beginScan c i) owner
  | collision (S j) (fresh : j ∉ S) (hit : flag j = .two) :
      Move c i owner flag (.check S) (.readFlag j) (.set1 true) owner
  | more (S j) (fresh : j ∉ S) (clear : flag j ≠ .two) (left : insert j S ≠ Finset.univ) :
      Move c i owner flag (.check S) (.readFlag j) (.check (insert j S)) owner
  | last (S j) (fresh : j ∉ S) (clear : flag j ≠ .two) (full : insert j S = Finset.univ) :
      Move c i owner flag (.check S) (.readFlag j) .leaveTry owner
  | grant : Move c i owner flag .leaveTry (.output .grant) .critical owner
  | release : Move c i owner flag .critical (.input .release) .reset owner
  | reset : Move c i owner flag .reset (.writeFlag .zero) .leaveExit owner
  | done : Move c i owner flag .leaveExit (.output .done) .remainder owner

abbrev Label (n : Nat) := Fin n × Event n

def Step (c : Convention) (s : State n) (a : Label n) (t : State n) :=
  Move c a.1 s.turn (fun j => (s.pc j).flag) (s.pc a.1) a.2 (t.pc a.1) t.turn ∧
    ∀ j, j ≠ a.1 → t.pc j = s.pc j

theorem step_equiv_with_peers (peers : 2 ≤ n) (s t : State n) (a : Label n) :
    Step .literal s a t ↔ Step .vacuous s a t := by
  have eqv {c d : Convention} {i o : Fin n} {f p e q v}
      (h : Move c i o f p e q v) : Move d i o f p e q v := by
    cases h <;> first | constructor <;> assumption | simpa [beginScan, show n ≠ 1 by omega] using
      (Move.announce (c := d) (i := i) (owner := o) (flag := f))
  exact and_congr (Iff.intro eqv eqv) Iff.rfl

abbrev Run (n : Nat) := Path (State n) (Label n)

structure Legal (c : Convention) (r : Run n) : Prop where
  start : ∃ owner, r.start = initial owner
  event : ∀ k a t, r.events.get? k = some (a,t) → Step c (r.stateAt k) a t

def Enabled (c : Convention) (s : State n) (i : Fin n) :=
  ∃ e t, e.localTask ∧ Step c s (i,e) t

def Occurs (r : Run n) (k : Nat) (i : Fin n) (e : Event n) :=
  ∃ t, r.events.get? k = some ((i,e),t)

/-- Weak fairness only for algorithm actions. The two environment inputs
can be withheld forever. Path.stateAt repeats a finite terminal state,
whereas Occurs always requires a real event. -/
def Fair (c : Convention) (r : Run n) :=
  ∀ i k, (∀ l ≥ k, Enabled c (r.stateAt l) i) →
    ∃ l ≥ k, ∃ e, e.localTask ∧ Occurs r l i e

def ExclusiveScans (s : State n) :=
  ∀ i j, i ≠ j → j ∈ (s.pc i).seen → i ∉ (s.pc j).seen

theorem flag_of_seen {p : PC n} {j} (h : j ∈ p.seen) : p.flag = .two := by
  cases p <;> simp_all [PC.flag, PC.seen]

private theorem scan_growth {c i o f p e q v} (h : Move c i o f p e q v)
    {j : Fin n} (ne : j ≠ i) (hj : j ∈ q.seen) : j ∈ p.seen ∨ f j ≠ .two := by
  cases h <;> simp_all [PC.seen, beginScan]
  all_goals first
    | split at hj <;> grind [PC.seen, Fin.ext_iff]
    | rename_i S x _ _ full
      have hj' : j ∈ insert x S := full ▸ Finset.mem_univ j
      grind
    | grind

theorem exclusive_step {c} {s t : State n} {a} (h : Step c s a t) (old : ExclusiveScans s) :
    ExclusiveScans t := by
  obtain ⟨actor,e⟩ := a
  obtain ⟨move,frame⟩ := h
  have forward (j : Fin _) (ne : j ≠ actor) (mem : j ∈ (t.pc actor).seen) :
      actor ∉ (t.pc j).seen := by
    rw [frame j ne]
    intro back
    rcases scan_growth move ne mem with prev | clear
    · exact old _ _ ne.symm prev back
    · exact clear (flag_of_seen back)
  intro i j ne mem back
  by_cases hi : i = actor
  · subst i; exact forward j ne.symm mem back
  by_cases hj : j = actor
  · subst j; exact forward i ne back mem
  rw [frame i hi] at mem
  rw [frame j hj] at back
  exact old i j ne mem back

theorem exclusive_prefix {c} {r : Run n} (legal : Legal c r) (k) :
    ExclusiveScans (r.stateAt k) := by
  induction k with
  | zero =>
    obtain ⟨o,ho⟩ := legal.start
    simp [Path.stateAt, ho, initial, ExclusiveScans, PC.seen]
  | succ k ih =>
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt,he] using ih
    | some x =>
      obtain ⟨a,t⟩ := x
      simpa [Path.stateAt,he] using exclusive_step (legal.event k a t he) ih

theorem mutex {c} {r : Run n} (legal : Legal c r) (k) {i j}
    (hi : ((r.stateAt k).pc i).region = .critical)
    (hj : ((r.stateAt k).pc j).region = .critical) : i = j := by
  have full {p : PC n} (h : p.region = .critical) : p.seen = Finset.univ := by
    cases p <;> simp_all [PC.region, PC.seen]
  by_contra ne
  exact exclusive_prefix legal k i j ne (by simp [full hi]) (by simp [full hj])

def Cyclic (before : Region) (e : Event n) (after : Region) : Prop :=
  match e with
  | .input b => before = b.source ∧ after = b.target
  | .output b => before = b.source ∧ after = b.target
  | _ => before = after

theorem cyclic_step {c} {s t : State n} {a} (h : Step c s a t) :
    Cyclic (s.pc a.1).region a.2 (t.pc a.1).region := by
  have aux {i o : Fin n} {f p e q v} (m : Move c i o f p e q v) : Cyclic p.region e q.region := by
    by_cases singleton : c = .vacuous ∧ n = 1 <;> cases m <;> simp [singleton, Cyclic, PC.region, Request.source, Request.target, Reply.source,
    Reply.target, beginScan]
  exact aux h.1

end DistributedAlgorithms.MutualExclusion.Dijkstra
