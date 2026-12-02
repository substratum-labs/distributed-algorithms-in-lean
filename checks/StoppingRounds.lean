import DistributedAlgorithms.StoppingRounds

open DistributedAlgorithms.StoppingRounds
open DistributedAlgorithms.StoppingConsensus (live emitted)

namespace StoppingRoundsChecks

universe u v

/-- Unpack the existential execution and check the operational statement for
arbitrary carriers, including decision events strictly before the deadline. -/
theorem general_no_event {n f : Nat} {S : Type u} {M : Type v} (P : Program n S M)
    (hn : f+2 ≤ n) (solves : Solves P f) :
    ∃ x s g i, (stopped s).length ≤ f ∧ s i = none ∧
      ∀ k ≤ f, event P ⟨x,s,g⟩ k i = none := by
  obtain ⟨⟨x,s,g⟩, i, budget, survivor, empty⟩ := stopping_round_lower_bound P hn solves
  exact ⟨x,s,g,i,budget,survivor,(latch_none_iff P _ _ _).mp empty⟩

/-- Hand-computed rows in identity order. A stopped cell still has local storage. -/
abbrev Cell := Bool × Bool × Option Bool

def up (x : Bool) (seen : Option Bool := none) : Cell := (true, x, seen)
def down (x : Bool) (seen : Option Bool := none) : Cell := (false, x, seen)
def decided (x : Bool) : Cell := up x (some x)

def row {n : Nat} (P : Program n Bool Bool) (e : Execution n) (t : Nat) : List Cell :=
  (List.finRange n).map fun q =>
    let storage := run P e t q
    (live e.stop t q, storage.state, storage.seen)

def history {n : Nat} (P : Program n Bool Bool) (e : Execution n) (depth : Nat) : List (List Cell) :=
  (List.range (depth+1)).map (row P e)

theorem one_table : ∀ a : Bool,
    history oneProcess (.initial (fun _ => a)) 1 = [[decided a], [decided a]] ∧
    history oneProcess ⟨fun _ => a, fun _ => some 0, fun _ _ _ => false⟩ 1 =
      [[decided a], [down a (some a)]] := by decide

/-- Exhaust both sender identities, both input bits and the directed fragment bit. Compare a never
stopping sender, a sender stopping immediately, and senders stopping at 1 or 2. -/
def pairRun (sender : Fin 2) (a b fragment : Bool) (k : Option Nat) : Execution 2 :=
  ⟨fun i => if i = sender then a else b, fun i => if i = sender then k else none, fun _ _ _ => fragment⟩

def pairCells (sender : Fin 2) (own other : Cell) :=
  if sender = 0 then [own, other] else [other, own]

theorem pair_table : ∀ (sender : Fin 2) (a b g : Bool),
    let init := pairCells sender (up a) (up b)
    let z := a && b
    let both := [decided z, decided z]
    let late := pairCells sender (down z (some z)) (decided z)
    let immediate := pairCells sender (down a) (decided (if g then z else b))
    history twoProcess (pairRun sender a b g none) 3 = [init, both, both, both] ∧
    history twoProcess (pairRun sender a b g (some 0)) 3 = [init, immediate, immediate, immediate] ∧
    history twoProcess (pairRun sender a b g (some 1)) 3 = [init, both, late, late] ∧
    history twoProcess (pairRun sender a b g (some 2)) 3 = [init, both, both, late] := by
  intro sender a b g
  have side : sender = 0 ∨ sender = 1 := by omega
  rcases side with h | h <;> subst sender <;> cases a <;> cases b <;> cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem unanimous_true_silent :
    (run twoProcess (pairRun 0 true true false (some 0)) 1 1).seen = some true := by decide

/-- A binary payload can relay a true bit. Every sender omits its port to 3.
The decision at 2 tests that a new raw value cannot overwrite an earlier one. -/
def packet : Program 4 Bool Bool where
  init _ x := x
  send _ _ q x := if q = 3 then none else some x
  next _ _ x inbox := x || (List.finRange 4).any (fun u => inbox u == some true)
  decide t q x :=
    if t = 0 ∧ q = 0 ∨ t = 1 ∧ q = 1 then some x
    else if t = 2 then some (!x) else none

def zeroRoot := quiet (n := 4) (fun _ => false) 0
def root := quiet (n := 4) (fun i => i == 0) 0
def emptyMask (_ : Fin 4) := false
def only (r : Fin 4) (q : Fin 4) := q == r
def fullMask (_ : Fin 4) := true

def empty := root.crash 0 (by decide) emptyMask
def proper := root.crash 0 (by decide) (only 1)
def full := root.crash 0 (by decide) fullMask
def zeroEmpty := zeroRoot.crash 0 (by decide) emptyMask
def emptyThenStop := empty.crash 1 (by decide) emptyMask
def properThenStop := proper.crash 1 (by decide) emptyMask

def initialRow := [decided true, up false, up false, up false]
def cleanRow := [decided true, decided true, up true, up false]
def fullRow := [down true (some true), decided true, up true, up false]
def properRow := [down true (some true), decided true, up false, up false]
def emptyRow := [down true (some true), decided false, up false, up false]

theorem mask_table :
    history packet root.clean.exec 1 = [initialRow, cleanRow] ∧
    history packet full.exec 1 = [initialRow, fullRow] ∧
    history packet proper.exec 1 = [initialRow, properRow] ∧
    history packet empty.exec 1 = [initialRow, emptyRow] ∧
    stopped empty.exec.stop = [0] ∧ stopped proper.exec.stop = [0] ∧ stopped full.exec.stop = [0] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem different_receiver_views :
    run packet empty.exec 1 1 ≠ run packet proper.exec 1 1 ∧
    run packet proper.exec 1 2 ≠ run packet full.exec 1 2 := by decide

theorem optional_ports :
    emitted proper.exec.stop proper.exec.fragment 0 1 3 = true ∧ arrival packet proper.exec 0 1 3 = none ∧
    emitted proper.exec.stop proper.exec.fragment 0 1 2 = true ∧ arrival packet proper.exec 0 1 2 = some false ∧
    arrival packet proper.exec 0 1 1 = none := by decide

theorem post_crash :
    (∀ q, arrival packet full.exec 1 0 q = none) ∧
    run packet full.exec 2 0 = run packet full.exec 0 0 ∧ event packet full.exec 2 0 = none := by decide

theorem first_decision_sticks :
    (run packet full.exec 0 1).seen = none ∧ event packet full.exec 1 1 = some true ∧
    event packet full.exec 2 1 = some false ∧ (run packet full.exec 3 1).seen = some true := by decide

theorem input_link : LinkAt packet zeroRoot root 0 := ⟨by decide, by decide⟩

theorem both_alive_lift : Chain packet zeroRoot.clean root.clean := lift_link packet input_link

theorem full_schedule_link : LinkAt packet root.clean full 0 :=
  clean_full_link packet root 0 (by decide)

theorem moved_exception : LinkAt packet empty proper 1 :=
  mask_link packet root 0 (by decide) emptyMask (only 1) 1 (by decide)

/-- Changing only the mask bit at a port where the nominal packet is absent
preserves every view, including the recipient's. -/
theorem omission_noop :
    let masked := root.crash 0 (by decide) (only 3)
    emitted masked.exec.stop masked.exec.fragment 0 0 3 = true ∧
    emitted empty.exec.stop empty.exec.fragment 0 0 3 = false ∧
    (∀ q, run packet masked.exec 1 q = run packet empty.exec 1 q) := by decide

theorem one_sided_match : LinkAt packet (root.clean.silence 0) full.clean 0 := by
  have h := silence_link packet full_schedule_link
  rwa [silence_dead full 0 (by decide)] at h

theorem both_dead_clean : LinkAt packet zeroEmpty.clean empty.clean 0 := by
  have base : LinkAt packet zeroEmpty empty 0 := silence_link packet input_link
  have h := silence_link packet base
  rwa [silence_dead zeroEmpty 0 (by decide), silence_dead empty 0 (by decide)] at h

theorem second_stop_matches : LinkAt packet emptyThenStop properThenStop 1 :=
  silence_link packet moved_exception

def secondRow (old : Bool) :=
  [down true (some true), down old (some old), up false (some true), up false (some true)]

/-- Recipient 1 holds the only difference at depth 1. It can relay to 2
if it stays alive, or freeze with its distinct storage on the next stop. -/
theorem second_stop_table :
    history packet emptyThenStop.exec 2 = [initialRow, emptyRow, secondRow false] ∧
    history packet properThenStop.exec 2 = [initialRow, properRow, secondRow true] ∧
    stopped properThenStop.exec.stop = [0,1] ∧
    (run packet empty.clean.exec 2 2).state = false ∧ (run packet proper.clean.exec 2 2).state = true := by
  decide

/-- Compare all live bits, payload storage and latches in the lopsided and
already-dead cases. In the last comparison even the frozen dead storage differs. -/
theorem silent_extension_table :
    let rest := [decided true, up true (some false), up false (some true)]
    let left := root.clean.silence 0
    history packet left.exec 2 = [initialRow, cleanRow, down true (some true) :: rest] ∧
    history packet full.clean.exec 2 = [initialRow, fullRow, down true (some true) :: rest] ∧
    let tail₀ := [up false, up false, up false]
    let tail₁ := [decided false, up false, up false]
    let tail₂ := [decided false, up false (some true), up false (some true)]
    history packet zeroEmpty.clean.exec 2 =
      [decided false :: tail₀, down false (some false) :: tail₁, down false (some false) :: tail₂] ∧
    history packet empty.clean.exec 2 = [initialRow, emptyRow, down true (some true) :: tail₂] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def simultaneous : Execution 4 where
  input i := i == 0
  stop i := if i.val < 2 then some 0 else none
  fragment _ i q := if i = 0 then q == 2 else q.val % 2 == 0

theorem simultaneous_table :
    let first := [down true (some true), down false, up true, up false]
    let later := [down true (some true), down false, up true (some false), up false (some true)]
    stopped simultaneous.stop = [0,1] ∧ history packet simultaneous 3 = [initialRow, first, later, later] := by
  decide

end StoppingRoundsChecks

#print axioms run
#print axioms frozen
#print axioms seen_succ
#print axioms latch_none_iff
#print axioms latch_witness
#print axioms Prefix.live_iff
#print axioms Reachable.budget
#print axioms run_before_crash
#print axioms crash_changes_schedule
#print axioms arrival_clean
#print axioms arrival_crash
#print axioms initial_chain
#print axioms clean_full_link
#print axioms mask_link
#print axioms full_empty_chain
#print axioms silence_dead_stopped
#print axioms silence_arrival
#print axioms silence_link
#print axioms lift_link
#print axioms round_chain
#print axioms shared_observer
#print axioms transfer_chain
#print axioms stopping_round_lower_bound
#print axioms one_deadline
#print axioms one_solves
#print axioms two_deadline
#print axioms two_agreement
#print axioms two_unanimity
#print axioms two_solves
#print axioms StoppingRoundsChecks.moved_exception
#print axioms StoppingRoundsChecks.second_stop_table
#print axioms StoppingRoundsChecks.pair_table
