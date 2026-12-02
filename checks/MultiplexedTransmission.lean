import DistributedAlgorithms.MultiplexedTransmission

open DistributedAlgorithms.MultiplexedTransmission

namespace MultiplexedTransmissionChecks

open DistributedAlgorithms.ConsistentBroadcast (count)

def shared : Config 4 0 where
  edge _ _ := true
  paths s d _ := if s = 0 ∧ d = 3 then [0, 1, 3]
    else if s = 0 ∧ d = 2 then [0, 1, 2] else [s, d]

def quiet (n : Nat) : Environment n Nat where
  good _ := true
  faulty _ _ _ := []

def values : Fin 4 → Fin 4 → Option Nat := fun s d =>
  if s = 0 ∧ d = 2 then some 12 else if s = 0 ∧ d = 3 then some 13 else none

-- Ultimate destinations 2 and 3 share the physical port 0 → 1.
example : localSend shared 0 1 (initialLocal 0 (values 0)) 1 =
    [⟨0, 2, 0, 12⟩, ⟨0, 3, 0, 13⟩] := by decide
example : run shared (quiet 4) values 2 3 0 3 0 = some 13 := by decide

example : Valid shared := by decide
example : InternallyDisjoint shared := by decide
example : initialLocal (f := 0) (0 : Fin 4) (values 0) 0 2 0 = some 12 ∧
    initialLocal (f := 0) (0 : Fin 4) (values 0) 0 3 0 = some 13 ∧
    initialLocal (f := 0) (1 : Fin 4) (fun _ => some 88) 0 3 0 = none := by decide
example : run shared (quiet 4) values 1 1 0 2 0 = some 12 ∧
    run shared (quiet 4) values 1 1 0 3 0 = some 13 ∧
    run shared (quiet 4) values 1 3 0 3 0 = none := by decide
example : localSend shared 1 2 (run shared (quiet 4) values 1 1) 2 = [⟨0, 2, 0, 12⟩] ∧
    localSend shared 1 2 (run shared (quiet 4) values 1 1) 3 = [⟨0, 3, 0, 13⟩] := by decide

/-- Independently enumerate actual physical lists, using sender/receiver order. -/
def physicalCount {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (r : Nat) (old : State n f Nat) : Nat :=
  ((List.finRange n).map fun p => if e.good p then
    ((List.finRange n).map fun q => if p ≠ q then (port c e r old p q).length else 0).sum
    else 0).sum

def physicalCounts {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (input : Fin n → Fin n → Option Nat) (rounds : Nat) : List Nat :=
  (List.range rounds).map fun r => physicalCount c e r (run c e input (r - 1))

def projectedCounts {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (input : Fin n → Fin n → Option Nat) (rounds : Nat) : List Nat :=
  (List.range rounds).map fun r => sumFin fun s => sumFin fun d => if s = d then 0 else
    (DistributedAlgorithms.PathTransmission.events (c.channel s d) (projectEnvironment e s d) r
      (DistributedAlgorithms.PathTransmission.run (c.channel s d)
        (projectEnvironment e s d) (input s d) (r - 1))).length

example : physicalCounts shared (quiet 4) values 5 = [0, 2, 2, 0, 0] := by decide
example : physicalCounts shared (quiet 4) values 5 =
    projectedCounts shared (quiet 4) values 5 := by decide
example : messages shared (quiet 4) values 5 = 4 := by decide
-- Two reports in a single envelope count as two, not one.
example : (port shared (quiet 4) 1 (initial values) 0 1).length = 2 := by decide

/-- Explicit finite certificates; the other distinct channels repeat a direct
route. No path-list injectivity is required. Boolean loops are intentional. -/
def mixed : Config 5 1 where
  edge _ _ := true
  paths s d i := if s = 0 ∧ d = 4 then
    if i = 0 then [0, 4] else if i = 1 then [0, 1, 4] else [0, 2, 3, 4]
    else [s, d]

def mixedInput (value : Option Nat) : Fin 5 → Fin 5 → Option Nat :=
  fun s d => if s = 0 ∧ d = 4 then value else none

example : Valid mixed := by decide
example : InternallyDisjoint mixed := by decide
example : ¬ DistributedAlgorithms.PathTransmission.InjectivePaths (mixed.channel 1 4) := by decide

def injected : Environment 5 Nat where
  good p := decide (p ≠ 2)
  faulty r p q :=
    if r = 2 ∧ p = 2 ∧ q = 3 then
      [⟨99, 4, 2, 100⟩, ⟨0, 99, 2, 101⟩, ⟨0, 3, 2, 102⟩, ⟨4, 0, 2, 103⟩,
       ⟨0, 4, 99, 104⟩, ⟨0, 4, 2, 9⟩, ⟨0, 4, 2, 11⟩]
    else if p = 2 ∧ q = 4 then [⟨0, 4, 0, 42⟩, ⟨0, 4, 1, 42⟩, ⟨0, 4, 2, 42⟩]
    else []

def destinationRow {n f : Nat} (c : Config n f) (e : Environment n Nat)
    (input : Fin n → Fin n → Option Nat) (s d : Fin n) (t : Nat) : List (Option Nat) :=
  (List.finRange (2 * f + 1)).map (run c e input t d s d)

example : count (fun p => !injected.good p) = 1 := by decide
-- Faulty physical lists survive verbatim, with channel filtering before parsing.
example : port mixed injected 2 (run mixed injected (mixedInput (some 7)) 1) 2 3 =
    [⟨99, 4, 2, 100⟩, ⟨0, 99, 2, 101⟩, ⟨0, 3, 2, 102⟩, ⟨4, 0, 2, 103⟩,
     ⟨0, 4, 99, 104⟩, ⟨0, 4, 2, 9⟩, ⟨0, 4, 2, 11⟩] := by decide
example : project (0 : Fin 5) 4 (injected.faulty 2 2 3) =
    [⟨99, 104⟩, ⟨2, 9⟩, ⟨2, 11⟩] := by decide
example : DistributedAlgorithms.PathTransmission.parse 2
    (project (0 : Fin 5) 4 (injected.faulty 2 2 3)) = some 9 := by decide
-- The virtual receiver is 4, while this physical receiver is 3. The packet
-- aimed at virtual receiver 3 cannot supply the channel (0,4)'s value.
example : run mixed injected (mixedInput (some 7)) 2 3 0 4 2 = some 9 ∧
    run mixed injected (mixedInput (some 7)) 2 3 0 3 2 = none := by decide
-- Distinct recipient lists from the same physical sender remain distinct.
example : port mixed injected 2 (initial (mixedInput (some 7))) 2 4 =
    [⟨0, 4, 0, 42⟩, ⟨0, 4, 1, 42⟩, ⟨0, 4, 2, 42⟩] := by decide
example : run mixed injected (mixedInput (some 7)) 2 4 0 4 1 = some 7 := by decide
-- Honest 3 forwards its own previously received 9, never the source's 7.
example : port mixed injected 3 (run mixed injected (mixedInput (some 7)) 2) 3 4 =
    [⟨0, 4, 2, 9⟩] := by decide
example : destinationRow mixed injected (mixedInput (some 7)) 0 4 3 =
    [some 7, some 7, some 9] := by decide
-- Finished hops ignore late packets, even matching channel and route tags.
example : destinationRow mixed injected (mixedInput (some 7)) 0 4 6 =
    [some 7, some 7, some 9] := by decide
example : DistributedAlgorithms.PathTransmission.decode 1
    (run mixed injected (mixedInput (some 7)) 6 4 0 4) = some 7 := by decide
example : physicalCounts mixed injected (mixedInput (some 7)) 6 =
    [0, 3, 1, 1, 0, 0] := by decide
example : physicalCounts mixed injected (mixedInput (some 7)) 6 =
    projectedCounts mixed injected (mixedInput (some 7)) 6 := by decide
example : messages mixed injected (mixedInput (some 7)) 6 = 5 := by decide
-- Silent input can still incur one counted honest forward of the bad injection.
example : destinationRow mixed injected (mixedInput none) 0 4 4 =
    [none, none, some 9] := by decide
example : DistributedAlgorithms.PathTransmission.decode 1
    (run mixed injected (mixedInput none) 4 4 0 4) = none := by decide
example : physicalCounts mixed injected (mixedInput none) 6 = [0, 0, 0, 1, 0, 0] := by decide
example : physicalCounts mixed injected (mixedInput none) 6 =
    projectedCounts mixed injected (mixedInput none) 6 := by decide
example : messages mixed injected (mixedInput none) 6 = 1 := by decide
example : messages mixed (quiet 5) (mixedInput none) 6 = 0 := by decide

-- Instantiate the general theorem at every later boundary and with arbitrary
-- Option payloads; executable certificates, including duplicate direct paths.
example (value : Option Nat) (t : Nat) (ht : 4 ≤ t) :
    DistributedAlgorithms.PathTransmission.decode 1
      (run mixed injected (mixedInput value) t 4 0 4) = value := by
  exact reliable_transmission mixed injected (mixedInput value) 0 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t ht
example (input : Fin 5 → Fin 5 → Option Nat) (t : Nat) :
    messages mixed injected input t ≤ 5 * 4 * 3 * 4 :=
  messages_bound mixed injected input (by decide) t

/-- Unknown source/destination, wrong virtual receiver, and out-of-range route
tags cannot supply a scheduled slot. Empty match overwrites an old value. -/
def wrongTags : Environment 5 Nat where
  good := injected.good
  faulty _ _ _ := [⟨99, 4, 2, 100⟩, ⟨0, 99, 2, 101⟩, ⟨0, 3, 2, 102⟩, ⟨0, 4, 99, 103⟩]

example : run mixed wrongTags (mixedInput (some 7)) 2 3 0 4 2 = none := by decide
example : localNext mixed 3 2 (fun _ _ _ => some 55) (fun _ => wrongTags.faulty 2 2 3)
    0 4 2 = none := by decide
-- Other slots retain their old cache when unscheduled, including self channels.
example : localNext mixed 3 2 (fun _ _ _ => some 55) (fun _ => wrongTags.faulty 2 2 3)
    0 3 2 = some 55 ∧
    localNext mixed 3 2 (fun _ _ _ => some 55) (fun _ => wrongTags.faulty 2 2 3)
      0 0 2 = some 55 := by decide

/-- Asymmetric raw topology: the reverse edge remains present. -/
def blocked : Config 5 1 := { mixed with edge := fun p q => decide (¬ (p = 2 ∧ q = 3)) }
example : blocked.edge 2 3 = false ∧ blocked.edge 3 2 = true := by decide
example : port blocked injected 2 (fun _ _ _ _ => some 7) 2 3 = [] := by decide
example : run blocked injected (mixedInput (some 7)) 2 3 0 4 2 = none := by decide
example : localSend blocked 2 2 (fun _ _ _ => some 7) 3 = [] := by decide
-- Physical loops and round zero stay silent even for arbitrary bad lists.
example : port mixed wrongTags 2 (fun _ _ _ _ => some 7) 2 2 = [] := by decide
example : port mixed wrongTags 0 (fun _ _ _ _ => some 7) 2 3 = [] := by decide
example : localSend mixed 2 2 (fun _ _ _ => some 7) 2 = [] := by decide

/-- n=2, f=0, one physical hop. Deliberately malformed diagonal routes would
emit packets if virtual self channels were not excluded. -/
def tiny : Config 2 0 where
  edge _ _ := true
  paths s d _ := if s = d then [0, 1, 0] else [s, d]

def tinyInput : Fin 2 → Fin 2 → Option Nat := fun s d => some (10 * s.val + d.val)
example : Valid tiny := by decide
example : InternallyDisjoint tiny := by decide
example : localSend tiny 0 1 (initialLocal 0 (tinyInput 0)) 1 = [⟨0, 1, 0, 1⟩] := by decide
example : localSend tiny 1 1 (initialLocal 1 (tinyInput 1)) 0 = [⟨1, 0, 0, 10⟩] := by decide
example : run tiny (quiet 2) tinyInput 1 1 0 1 0 = some 1 ∧
    run tiny (quiet 2) tinyInput 1 0 1 0 0 = some 10 := by decide
example : run tiny (quiet 2) tinyInput 3 0 0 0 0 = some 0 ∧
    run tiny (quiet 2) tinyInput 3 1 0 0 0 = none := by decide
example : physicalCounts tiny (quiet 2) tinyInput 4 = [0, 2, 0, 0] := by decide
example : physicalCounts tiny (quiet 2) tinyInput 4 =
    projectedCounts tiny (quiet 2) tinyInput 4 := by decide
example : messages tiny (quiet 2) tinyInput 4 = 2 := by decide
example : messages tiny (quiet 2) (fun _ _ => none) 4 = 0 := by decide
example (input : Fin 2 → Fin 2 → Option Nat) (t : Nat) (ht : 1 ≤ t) :
    DistributedAlgorithms.PathTransmission.decode 0 (run tiny (quiet 2) input t 1 0 1) =
      input 0 1 :=
  reliable_transmission tiny (quiet 2) input 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) t ht

/-- Raw malformed path with a physical self hop: its scheduled read is empty,
so the subsequent real hop forwards absence, despite a nonempty source value. -/
def selfHop : Config 2 0 where
  edge _ _ := true
  paths _ _ _ := [0, 0, 1]
example : localSend selfHop 0 1 (fun _ _ _ => some 7) 0 = [] := by decide
example : run selfHop (quiet 2) (fun _ _ => some 7) 2 1 0 1 0 = none := by decide

/-- Deliberate virtual-tag swap in a raw faulty transcript. This f=0 run has a
bad relay, so it intentionally does not satisfy the delivery theorem's budget.
Only packet tags change: the correctly tagged run delivers, the swapped one
does not. A parser ignoring the channel tags would fail this discrimination. -/
def tagMutation (swap : Bool) : Environment 4 Nat where
  good p := decide (p ≠ 1)
  faulty r p q := if r = 2 ∧ p = 1 ∧ q = 3 then
    if swap then [⟨3, 0, 0, 13⟩] else [⟨0, 3, 0, 13⟩]
    else []

example : run shared (tagMutation false) values 2 3 0 3 0 = some 13 := by decide
example : run shared (tagMutation true) values 2 3 0 3 0 = none := by decide
example : DistributedAlgorithms.PathTransmission.decode 0
    (run shared (tagMutation false) values 2 3 0 3) ≠
    DistributedAlgorithms.PathTransmission.decode 0
      (run shared (tagMutation true) values 2 3 0 3) := by decide

-- Arbitrary faulty data supplied for good physical senders is not appended.
def honestNoise : Environment 4 Nat where
  good _ := true
  faulty _ _ _ := [⟨0, 2, 0, 999⟩, ⟨0, 3, 0, 999⟩]
example : port shared honestNoise 1 (initial values) 0 1 =
    [⟨0, 2, 0, 12⟩, ⟨0, 3, 0, 13⟩] := by decide
example : run shared honestNoise values 2 3 0 3 0 = some 13 := by decide

end MultiplexedTransmissionChecks

#print axioms localSend_project
#print axioms honestPort_project
#print axioms port_project
#print axioms step_project
#print axioms run_project
#print axioms localNext_channel_congr
#print axioms reliable_transmission
#print axioms channel_physical_count
#print axioms roundMessages_eq_channels
#print axioms messages_eq_channels
#print axioms messages_bound
#print axioms silent_messages
