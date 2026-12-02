import DistributedAlgorithms.Coordination
#print axioms DistributedAlgorithms.Coordination.adjacent_cut_sender
#print axioms DistributedAlgorithms.Coordination.blocked_locality
#print axioms DistributedAlgorithms.Coordination.no_deterministic_agreement

open DistributedAlgorithms DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission
open DistributedAlgorithms.Coordination

def zeroMachine : Protocol 2 Bool Bool Unit where
  edge := fun u v => u != v
  init := fun _ _ => false
  send := fun _ _ _ => none
  update := fun _ _ _ => false

def ownMachine : Protocol 2 Bool Bool Unit where
  edge := fun u v => u != v
  init := fun _ b => b
  send := fun _ _ _ => none
  update := fun _ s _ => s

def observe (_ : Fin 2) (s : Bool) : Option Bool := some s

theorem zero_run (input : Fin 2 → Bool) (mask : Mask 2) (v : Fin 2) (t : Nat) :
    Omission.run zeroMachine input mask t v = false := by
  cases t <;> rfl

example (input : Fin 2 → Bool) (mask : Mask 2) (v w : Fin 2) (t u : Nat) :
    observe v (Omission.run zeroMachine input mask t v) =
      observe w (Omission.run zeroMachine input mask u w) := by
  simp [observe, zero_run]
example (input : Fin 2 → Bool) (mask : Mask 2) (v : Fin 2) :
    ∃ t b, observe v (Omission.run zeroMachine input mask t v) = some b :=
  ⟨0, false, rfl⟩
example : observe 0 (Omission.run zeroMachine (fun _ => true) allOpen 0 0) = some false := rfl

theorem own_run (input : Fin 2 → Bool) (mask : Mask 2) (v : Fin 2) (t : Nat) :
    Omission.run ownMachine input mask t v = input v := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

def mixedInput (v : Fin 2) : Bool := v == 0
example (v : Fin 2) : ∃ t b, observe v (Omission.run ownMachine mixedInput allBlocked t v) = some b :=
  ⟨0, mixedInput v, rfl⟩
example : observe 0 (Omission.run ownMachine mixedInput allBlocked 0 0) ≠
    observe 1 (Omission.run ownMachine mixedInput allBlocked 0 1) := by decide

-- Both directions send in round zero; the second cut removes 1→0 only.
def echo : Protocol 2 Bool Bool Bool where
  edge := fun u v => u != v
  init := fun _ b => b
  send := fun _ s _ => some s
  update := fun v _ inbox => (inbox (if v = 0 then 1 else 0)).getD false

def echoInput (v : Fin 2) : Bool := v == 1
example : Omission.run echo echoInput (cut 2) 1 0 = true := by decide
example : Omission.run echo echoInput (cut 1) 1 0 = false := by decide
example : Omission.run echo echoInput (cut 2) 1 1 = false := by decide
example : Omission.run echo echoInput (cut 1) 1 1 = false := by decide
example (t : Nat) : Omission.run echo echoInput (cut 2) t 1 =
    Omission.run echo echoInput (cut 1) t 1 := by
  simpa [sender] using adjacent_cut_sender echo echoInput 1 t

-- A timing example only: the constant true observation fails all-zero validity.
namespace DecisionTiming

/-- The close-of-round counter and a bit recording any incoming acknowledgement. -/
abbrev Local := Nat × Bool

def machine : Protocol 2 Bool Local Unit where
  edge := fun u v => u != v
  init := fun _ _ => (0,false)
  send := fun _ s _ => if s.1 = 0 then some () else none
  update := fun v s inbox => (s.1+1, s.2 || (inbox (if v = 0 then 1 else 0)).isSome)

def decision (late : Nat) (s : Local) : Option Bool :=
  if s.2 || decide (late ≤ s.1) then some true else none

-- The reliable execution has both decisions in round one. Under cut 1, the
-- unchanged sender still decides then, even though the receiver can decide later.
example : ∀ v : Fin 2, decision 5 (Omission.run machine (fun _ => true) allOpen 1 v) = some true := by decide
example : decision 5 (Omission.run machine (fun _ => true) (cut 1) 1 1) = some true := by decide
example : decision 5 (Omission.run machine (fun _ => true) (cut 1) 1 0) = none := by decide
example : decision 5 (Omission.run machine (fun _ => true) (cut 1) 5 0) = some true := by decide

end DecisionTiming
