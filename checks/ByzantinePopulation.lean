import DistributedAlgorithms.ByzantinePopulation

open DistributedAlgorithms.ByzantineLower
open DistributedAlgorithms.ByzantinePopulation

-- Nonempty blocks, nonmultiples of three, and both tight and slack budgets.
example : (List.finRange 3).map (fun p => (block p).val) = [0, 1, 2] := by decide
example : (List.finRange 4).map (fun p => (block p).val) = [0, 1, 2, 0] := by decide
example : (List.finRange 5).map (fun p => (block p).val) = [0, 1, 2, 0, 1] := by decide
example : (List.finRange 7).map (fun p => (block p).val) = [0, 1, 2, 0, 1, 2, 0] := by decide
example : (List.finRange 3).map (fun b => (blockMembers 3 b).length) = [1, 1, 1] := by decide
example : (List.finRange 3).map (fun b => (blockMembers 4 b).length) = [2, 1, 1] := by decide
example : (List.finRange 3).map (fun b => (blockMembers 5 b).length) = [2, 2, 1] := by decide
example : (List.finRange 3).map (fun b => (blockMembers 7 b).length) = [3, 2, 2] := by decide
example : ∀ b : Fin 3, ∃ p : Fin 7, block p = b := block_nonempty (by decide)
example (b : Fin 3) : (blockMembers 3 b).length ≤ 1 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 4 b).length ≤ 2 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 5 b).length ≤ 2 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 7 b).length ≤ 3 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 3 b).length ≤ 4 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 4 b).length ≤ 5 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 5 b).length ≤ 3 := block_size (by decide) b
example (b : Fin 3) : (blockMembers 7 b).length ≤ 6 := block_size (by decide) b
example : (List.finRange 7).map (fun p => (blockIndex (f := 6) (by decide) p).val) =
    [0, 0, 0, 1, 1, 1, 2] := by decide
example : (List.finRange 3).map (fun b => (representative (n := 7) (by decide) b).val) =
    [0, 1, 2] := by decide

/- Every identity, port, old state and round affects this fixture. `selfSeen`
records the actual self inbox; weighted slots detect sender/receiver swaps.
This is a protocol for testing the compiler, not a consensus solution. -/
private structure FixtureState where
  input : Bool
  code : Nat
  selfSeen : Option Nat
  deriving DecidableEq, Repr

private def fixture (n : Nat) : Protocol n FixtureState Nat where
  init p bit := ⟨bit, 10 * p.val + (if bit then 7 else 2), none⟩
  send p q t s :=
    if (p.val + 2 * q.val + t) % 4 = 0 then none
    else some (100 * p.val + 10 * q.val + 3 * t + s.code)
  next p t s received :=
    ⟨s.input, s.code + 100 * p.val + 10 * t +
      ((List.finRange n).map (fun q => (q.val + 1) * (received q).getD (q.val + 1))).sum,
      received p⟩
  decide p t s := if p.val + 2 ≤ t then some s.input else none

private def reduced : Protocol 3 (Fin 7 → FixtureState) (Matrix 7 Nat) :=
  compile (fixture 7) (by decide)

/-- Faulty block 1 sends arbitrary matrices with recipient-dependent payloads,
missing individual entries, and missing whole packets. Good-block transcript
entries are also hostile, to detect accidental use of an external self slot. -/
private def reducedRun : Run 3 (Matrix 7 Nat) where
  input b := b == 2
  good b := b != 1
  faultyWire t b c :=
    if (t + c.val) % 3 = 0 then none
    else some (fun p q =>
      if (p.val + 2 * q.val + t) % 4 = 0 then none
      else some (7000 + 1000 * c.val + 100 * b.val + 10 * p.val + q.val + 3 * t))

example : faultCount reducedRun = 1 ∧ faultCount (liftRun reducedRun) = 2 := by decide
example : faultCount (liftRun reducedRun) ≤ 3 := lift_faultCount (by decide) reducedRun (by decide)
example : faultCount (liftRun reducedRun) ≤ 6 := lift_faultCount (by decide) reducedRun (by decide)
example : (List.finRange 3).map (fun bad =>
    faultCount (liftRun { reducedRun with good := fun b => b != bad })) = [3, 2, 2] := by decide
example : faultCount (liftRun { reducedRun with good := fun _ => true }) = 0 := by decide
example : (List.finRange 7).map (liftRun reducedRun).input =
    [false, false, true, false, false, true, false] := by decide

-- Both live recipient blocks see different values in the same faulty round.
example : decode (reducedRun.faultyWire 2 1 0) 1 0 = some 7116 ∧
    decode (reducedRun.faultyWire 2 1 2) 1 2 = some 9118 := by decide
-- A missing entire tuple and a missing entry of an otherwise present tuple.
example : reducedRun.faultyWire 0 1 0 = none ∧
    decode (reducedRun.faultyWire 0 1 2) 4 2 = none ∧
    decode (reducedRun.faultyWire 0 1 2) 1 2 = some 9112 := by decide
-- The original transcript decodes the real coordinates and receiver block.
example : (liftRun reducedRun).faultyWire 2 1 0 = some 7116 ∧
    (liftRun reducedRun).faultyWire 2 1 2 = some 9118 ∧
    (liftRun reducedRun).faultyWire 0 4 2 = none := by decide

-- Initial values for every owned component come from its block's input.
example : ∀ p : Fin 7,
    state (fixture 7) (liftRun reducedRun) 0 p =
      state reduced reducedRun 0 (block p) p := by decide
-- Direct computation of both executions at boundaries 1, 2, and 3.
-- These proofs deliberately do not invoke block_state or block_inbox.
example : ∀ p : Fin 7, reducedRun.good (block p) = true →
    state (fixture 7) (liftRun reducedRun) 1 p = state reduced reducedRun 1 (block p) p := by decide
example : ∀ p : Fin 7, reducedRun.good (block p) = true →
    state (fixture 7) (liftRun reducedRun) 2 p = state reduced reducedRun 2 (block p) p := by decide
example : ∀ p : Fin 7, reducedRun.good (block p) = true →
    state (fixture 7) (liftRun reducedRun) 3 p = state reduced reducedRun 3 (block p) p := by decide

-- Local original self messages include both omission and a concrete payload.
-- The arbitrary external original self transcript is ignored.
example : (liftRun reducedRun).faultyWire 0 2 2 = some 9222 ∧
    (state (fixture 7) (liftRun reducedRun) 1 2).selfSeen = some 247 ∧
    (state reduced reducedRun 1 2 2).selfSeen = some 247 ∧
    (state (fixture 7) (liftRun reducedRun) 1 0).selfSeen = none ∧
    (state reduced reducedRun 1 0 0).selfSeen = none := by decide
-- Another member of the same block sends locally from its own old state.
example : blockInbox (fixture 7) 0 0 (state reduced reducedRun 0 0)
    (fun _ => none) 0 3 = some 332 := by decide
-- Good tuples have the real coordinates and omit foreign rows/columns.
example : decode (reduced.send 0 2 0 (state reduced reducedRun 0 0)) 3 2 = some 352 ∧
    decode (reduced.send 0 2 0 (state reduced reducedRun 0 0)) 1 2 = none ∧
    decode (reduced.send 0 2 0 (state reduced reducedRun 0 0)) 3 0 = none := by decide

-- Deliberately inconsistent foreign components cannot affect owned behavior.
private def changedForeign (p : Fin 7) : FixtureState :=
  if block p = 0 then state reduced reducedRun 0 0 p else ⟨true, 999999, some 999999⟩

example : ∀ p q : Fin 7,
    decode (reduced.send 0 2 1 changedForeign) p q =
      decode (reduced.send 0 2 1 (state reduced reducedRun 0 0)) p q := by decide
example : ∀ p : Fin 7, block p = 0 →
    reduced.next 0 2 changedForeign (reducedRun.faultyWire 2 1) p =
      reduced.next 0 2 (state reduced reducedRun 0 0) (reducedRun.faultyWire 2 1) p := by decide
example : reduced.decide 0 2 changedForeign = reduced.decide 0 2 (state reduced reducedRun 0 0) := by
  decide
example : ∀ p : Fin 7, block p ≠ 0 →
    reduced.next 0 2 changedForeign (reducedRun.faultyWire 2 1) p = changedForeign p := by decide

-- The compiler observes the original representatives, at their original times.
example : observe reduced reducedRun 1 0 = none ∧
    observe reduced reducedRun 2 0 = some false ∧
    observe reduced reducedRun 3 2 = none ∧
    observe reduced reducedRun 4 2 = some true := by decide

-- Two-process mixed inputs, singleton masks, and actual source-run peer sends.
example : (twoMixedRun (M := Nat)).input 0 = false ∧
    (twoMixedRun (M := Nat)).input 1 = true ∧
    faultCount (twoMixedRun (M := Nat)) = 0 := by decide
example : faultCount (twoReplayRun (fixture 2) 0) = 1 ∧
    faultCount (twoReplayRun (fixture 2) 1) = 1 := by decide
example : (twoReplayRun (fixture 2) 0).faultyWire 0 1 0 = some 117 ∧
    (twoReplayRun (fixture 2) 1).faultyWire 0 0 1 = some 12 := by decide
example : ∀ t : Fin 5, ∀ p : Fin 2,
    state (fixture 2) (twoReplayRun (fixture 2) p) t.val p =
      state (fixture 2) twoMixedRun t.val p := by decide
-- Opposite values at unequal witness times survive replay back to the actual
-- fault-free run, exactly the cross-time contradiction used in the theorem.
example : observe (fixture 2) (twoReplayRun (fixture 2) 0) 1 0 = none ∧
    observe (fixture 2) (twoReplayRun (fixture 2) 0) 2 0 = some false ∧
    observe (fixture 2) (twoReplayRun (fixture 2) 1) 2 1 = none ∧
    observe (fixture 2) (twoReplayRun (fixture 2) 1) 3 1 = some true := by decide
example : observe (fixture 2) twoMixedRun 2 0 = some false ∧
    observe (fixture 2) twoMixedRun 3 1 = some true := by decide

example {S : Type u} {M : Type v} (P : Protocol n S M)
    (hn : 2 ≤ n) (hf : n ≤ 3 * f) : ¬ Solves P f :=
  no_population_protocol P hn hf

example {S : Type u} {M : Type v} (P : Protocol n S M)
    (hn : 2 ≤ n) (h : Solves P f) : 3 * f < n := population_necessity P hn h

-- The lower bound must exclude n=1: retaining and deciding one's own input
-- solves this model for every budget (an all-faulty run is vacuous).
private def singleton : Protocol 1 Bool Unit where
  init _ bit := bit
  send _ _ _ _ := none
  next _ _ s _ := s
  decide _ _ s := some s

private theorem singleton_state (r : Run 1 Unit) (t : Nat) (p : Fin 1) :
    state singleton r t p = r.input p := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

example (f : Nat) : Solves singleton f := by
  intro r _
  have observed : ∀ t p, observe singleton r t p = some (r.input p) := by
    intro t p
    change some (state singleton r t p) = some (r.input p)
    rw [singleton_state]
  constructor
  · intro p _
    exact ⟨0, r.input p, observed 0 p⟩
  · intro value unanimous p hp t decision hd
    rw [observed] at hd
    exact (Option.some.inj hd).symm.trans (unanimous p hp)
  · intro p q _ _ t₁ t₂ v₁ v₂ h₁ h₂
    have eq : p = q := by apply Fin.ext; omega
    subst q
    rw [observed] at h₁ h₂
    exact (Option.some.inj h₁).symm.trans (Option.some.inj h₂)

#print axioms block_size
#print axioms lift_faultCount
#print axioms block_inbox
#print axioms block_state
#print axioms compile_solves
#print axioms two_replay_state
#print axioms no_two_process_protocol
#print axioms no_population_protocol
#print axioms population_necessity
