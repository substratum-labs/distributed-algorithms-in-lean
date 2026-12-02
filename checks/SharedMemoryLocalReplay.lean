import DistributedAlgorithms.SharedMemory.LocalReplay

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.LocalReplay

namespace SharedMemoryLocalReplayChecks

inductive Cell where
  | count | flag

abbrev value : Cell → Type
  | .count => Nat
  | .flag => Bool

def number : (x : Cell) → value x → Nat
  | .count, v => v
  | .flag, v => if v = true then 1 else 0

abbrev model : Signature 2 where
  Var := Cell
  Value := value
  Proc _ := Nat
  User _ := Bool
  Port _ _ := Unit
  Local _ := Unit
  Access _ _ := Unit
  Private _ := Unit

def rules : Rules model where
  procStart _ p := p = 0
  varStart _ _ := True
  userStart _ u := u = true
  procInit _ := ⟨0, rfl⟩
  varInit x := by cases x <;> exact ⟨default, trivial⟩
  userInit _ := ⟨true, rfl⟩
  port _ p q := q = p
  localStep _ p q := q = p ∨ q = p + 1
  ready _ p := p = 0
  outcome := fun {_ x} _ _ v q w => q = number x v ∧ w = v
  accessTotal _ _ _ v := ⟨_, _, rfl, rfl⟩
  userPort := fun {_ d} _ u v => match d with
    | .input => u = true ∧ v = false
    | .output => v = u
  privateStep _ u v := v = !u
  procInput _ p := ⟨p, rfl⟩
  userInput _ u := ⟨u, rfl⟩

def store (k : Nat) : Heap model
  | .count => k
  | .flag => false

/-- The first pair specifies actor zero, the second pair specifies actor one. -/
def state (p : Nat) (u : Bool) (otherP : Nat) (otherU : Bool) (k : Nat) : State model :=
  (⟨fun i => if i = 0 then p else otherP, store k⟩,
    fun i => if i = 0 then u else otherU)

abbrev readCount : Action model := ⟨0, .access .count ()⟩
abbrev sendPort : Action model := ⟨0, .port .input ()⟩
abbrev bump : Action model := ⟨0, .internal ()⟩

theorem read_enabled (u v : Bool) (p k : Nat) :
    ∃ t, (closed rules).step (state 0 u p v k) readCount t :=
  (access_enabled_iff (R := rules) (i := 0) (x := Cell.count) ()).mpr rfl

theorem read_forces_count {u v : Bool} {p k : Nat} {t}
    (step : (closed rules).step (state 0 u p v k) readCount t) : t.1.proc 0 = k :=
  ((closed_step_iff rules).mp step).1.1.2.1.1

/-- Both reads are enabled. Every pair of results differs at the reader itself. -/
theorem different_count :
    (∃ t, (closed rules).step (state 0 true 0 false 4) readCount t) ∧
    (∃ t, (closed rules).step (state 0 true 0 false 9) readCount t) ∧
    ∀ t v, (closed rules).step (state 0 true 0 false 4) readCount t →
      (closed rules).step (state 0 true 0 false 9) readCount v → t.1.proc 0 ≠ v.1.proc 0 := by
  refine ⟨read_enabled .., read_enabled .., fun t v left right => ?_⟩
  rw [read_forces_count left, read_forces_count right]
  decide

/-- Both algorithm inputs are receptive. Only the first user can send. -/
theorem different_user :
    (∃ t, (closed rules).step (state 0 true 0 false 4) sendPort t) ∧
    ¬ (∃ t, (closed rules).step (state 0 false 0 false 4) sendPort t) := by
  constructor
  · exact (port_enabled_iff (R := rules) (i := 0) (d := .input) ()).mpr
      ⟨⟨0,rfl⟩, false, rfl, rfl⟩
  · intro enabled
    obtain ⟨_, v, hu, _⟩ := (port_enabled_iff (R := rules) (i := 0) (d := .input) ()).mp enabled
    cases hu

def events (otherP : Nat) (otherU : Bool) : List (Action model × State model) :=
  [(sendPort, state 0 false otherP otherU 4), (readCount, state 4 false otherP otherU 4),
   (bump, state 5 false otherP otherU 4)]

private theorem away {j : Fin 2} (hj : j ≠ 0) (p q otherP : Nat) (u v otherU : Bool) :
    (state p u otherP otherU 4).1.proc j = (state q v otherP otherU 4).1.proc j ∧
    (state p u otherP otherU 4).2 j = (state q v otherP otherU 4).2 j := by
  simp [state, hj]

theorem fragment_legal (p : Nat) (u : Bool) :
    (Path.ofList (state 0 true p u 4) (events p u)).Legal (closed rules) := by
  intro k a t hit
  match k with
  | 0 =>
    cases Option.some.inj hit
    exact (closed_step_iff rules).mpr
      ⟨⟨⟨rfl,rfl⟩, fun _ h => (away h 0 0 p false true u).1⟩,
       ⟨rfl,rfl⟩, fun _ h => (away h 0 0 p false true u).2⟩
  | 1 =>
    cases Option.some.inj hit
    exact (closed_step_iff rules).mpr
      ⟨⟨⟨rfl, ⟨rfl,rfl⟩, fun _ _ => rfl⟩, fun _ h => (away h 4 0 p false false u).1⟩,
       rfl, fun _ _ => rfl⟩
  | 2 =>
    cases Option.some.inj hit
    exact (closed_step_iff rules).mpr
      ⟨⟨⟨Or.inr rfl,rfl⟩, fun _ h => (away h 5 4 p false false u).1⟩,
       rfl, fun _ _ => rfl⟩
  | _+3 => contradiction

/-- Actor one's two coordinates differ. Actor zero can replay the particular
nondeterministic increment chosen in the original three-event fragment. -/
theorem different_other_actor :
    let s := state 0 true 7 true 4
    let t := state 0 true 23 false 4
    s.1.proc 1 ≠ t.1.proc 1 ∧ s.2 1 ≠ t.2 1 ∧
    ∃ ys, (Path.ofList t ys).Legal (closed rules) ∧
      viewedEvents 0 (events 7 true) = viewedEvents 0 ys := by
  refine ⟨by decide, by decide, replay_fragment (i := 0) (s := state 0 true 7 true 4) rfl (fragment_legal 7 true) ?_⟩
  intro e he
  simp only [events, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

#check system
#check users
#check closed
#check Indistinguishable
#check replay_fragment

#print axioms compatible
#print axioms initial_iff
#print axioms closed_step_iff
#print axioms other_actor_frame
#print axioms heap_frame
#print axioms private_system_stutters
#print axioms internal_users_stutter
#print axioms access_enabled_iff
#print axioms port_enabled_iff
#print axioms enabled_iff_of_view
#print axioms replay_step
#print axioms replay_fragment
#print axioms read_forces_count
#print axioms fragment_legal
#print axioms different_count
#print axioms different_user
#print axioms different_other_actor

end SharedMemoryLocalReplayChecks
