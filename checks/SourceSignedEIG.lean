import DistributedAlgorithms.SourceSignedEIGExamples

/-!
# Regressions for source-signed EIG agreement

Lynch, *Distributed Algorithms* (1996), §§6.2.3–4, printed pp. 115–116,
Exercise 6.16. Chapter 6 · [English](../docs/chapter-06.en.md#section-6-5).

-/

open DistributedAlgorithms.SourceSignedEIG
open DistributedAlgorithms.SourceSignedEIG.Examples

namespace DistributedAlgorithms.SourceSignedEIG.Checks

theorem unanimous_admitted : Admissible unanimous := by decide
theorem equivocation_admitted : Admissible equivocation := by decide

theorem unanimous_stock (p : Fin 3) (v : Nat) : v ∈ stock unanimous p ↔ v = 7 := by
  by_cases hp : p = 0 <;> simp [stock, unanimous, hp]

theorem unanimous_observation (m : Mode) (q : Fin 3) (good : unanimous.good q = true)
    (t : Nat) (due : 2 ≤ t) : observe m unanimous q t = some 7 := by
  rw [observe_from m unanimous q good t due, singleton_validity m unanimous 7 unanimous_stock q good]

-- All stocks contain 7 and both honest inputs equal 7, yet both decisions are 0.
example (p : Fin 4) : equivocation.input p = 7 := rfl
example : ∀ p, 7 ∈ stock equivocation p := by decide
example : 9 ∈ stock equivocation 0 := by decide

theorem equivocation_decision (m : Mode) (q : Fin 4) : decision m equivocation q = 0 := by
  apply default_of_conflict m equivocation equivocation_admitted 2 (by decide) (k := 1) (by decide)
  refine ⟨record 9 [0], List.mem_append_right _ ?_, by decide⟩
  cases m <;> decide

example (m : Mode) (q r : Fin 4) (hq : equivocation.good q = true) (hr : equivocation.good r = true) :
    observe m equivocation q 3 = observe m equivocation r 20 :=
  observations_agree m equivocation equivocation_admitted q r hq hr (by decide) (by decide)

example : Admissible lateRelease := by decide
example : Admissible oneHonest := by decide
example : Admissible noFaults := by decide
example : Admissible solo := by decide

-- Both honest ports broadcast to all, while the singleton-stock faulty port
-- supplies distinct bundles. Null labels add no value, even with default 0.
#guard delivery .ordinary unanimous 1 0 1 =
  [none, some (record 7 [0]), some (record 7 [0])]
#guard delivery .ordinary unanimous 1 0 2 = []
#guard (localState .ordinary unanimous 1 1).lookup [0] = some 7
#guard (localState .ordinary unanimous 1 2).lookup [0] = none
#guard rows (localState .optimized unanimous 2 1).layer = []
#guard rows (localState .optimized unanimous 2 2).layer = [([1, 0], 7)]
#guard (localState .optimized unanimous 2 2).lookup [] = some 7
#guard ([.ordinary, Mode.optimized].all fun m =>
  ([0, 1, 2, 3, 20].map (observe m unanimous 2)) == [none, none, some 7, some 7, some 7])
#guard observe .optimized unanimous 0 0 = some 99

-- Physical port order wins the cross-port tie. Malformed, source-invalid,
-- conflicting and repeated entries on port 0 produce just its first valid value.
#guard rows (localState .optimized equivocation 1 2).layer =
  [([0], 9), ([1], 15), ([2], 7), ([3], 7)]
#guard rows (localState .optimized equivocation 1 3).layer =
  [([0], 11), ([2], 7), ([3], 7)]
#guard rows (sent .ordinary equivocation 2 2) = [([0, 2], 9), ([1, 2], 15), ([3, 2], 7)]
#guard rows (sent .optimized equivocation 2 2) = [([0, 2], 9)]
#guard rows (sent .optimized equivocation 2 3) = [([0, 3], 11)]
#guard rows (sent .optimized equivocation 3 2) = []
#guard rows (sent .ordinary equivocation 3 2) = [([0, 1, 2], 13), ([0, 3, 2], 11)]
#guard (localState .optimized equivocation 3 2).values.eraseDups = [7, 9, 15, 13, 11]
#guard (localState .optimized equivocation 3 3).values.eraseDups = [7, 11, 9]
#guard (localState .ordinary equivocation 3 3).values.eraseDups = [7, 11, 9, 15, 13]
#guard ([.ordinary, Mode.optimized].all fun m =>
  [2, 3].all fun q => observe m equivocation q 3 == some 0)

-- Isolate verification failures. In particular signer 2 really signed the
-- value 9, but on [0,2]. It did not sign 9 on [1,2] or 11 on [0,2].
private def eqLog (t : Nat) := (run .optimized equivocation t).log
#guard !valid equivocation (eqLog 1) 1 0 (record 19 [0])
#guard !valid equivocation (eqLog 1) 1 0 (record 9 [0] 17)
#guard !valid equivocation (eqLog 3) 3 1 (record 9 [0, 1, 1])
#guard !valid equivocation (eqLog 3) 3 1 (record 13 [0, 1])
#guard !valid equivocation (eqLog 3) 3 0 (record 9 [0, 2, 1])
#guard !valid equivocation (eqLog 3) 3 1 (record 11 [0, 2, 1])
#guard !valid equivocation (eqLog 3) 3 0 (record 9 [1, 2, 0])
#guard !valid equivocation (eqLog 1) 3 1 (record 9 [0, 2, 1])
#guard valid equivocation (eqLog 2) 3 1 (record 9 [0, 2, 1])
#guard rows (receivePort equivocation (eqLog 3) 3 1 replayBundle) = [([0, 2, 1], 9)]
#guard rows (localState .optimized equivocation 3 2).layer = [([0, 2, 1], 9)]
#guard (localState .optimized equivocation 3 2).lookup [1, 2, 0] = none

-- The selected path is new in round three. Two earlier paths for the same
-- value did not trigger a relay. Receiver 4 first sees 9 in round four.
#guard stock lateRelease 1 = []
#guard rows (localState .optimized lateRelease 2 3).layer = [([0, 1], 7)]
#guard rows (localState .optimized lateRelease 3 3).layer = [([1, 0, 2], 9), ([0, 1, 2], 9)]
#guard rows (localState .optimized lateRelease 3 4).layer = []
#guard (List.range 5).map (fun t => rows (sent .optimized lateRelease t 3)) =
  [[], [([3], 7)], [], [], [([1, 0, 2, 3], 9)]]
#guard (List.range 5).map (fun t => (sent .ordinary lateRelease t 3).length) = [0, 1, 2, 1, 2]
#guard (List.range 5).map (fun t => (localState .optimized lateRelease t 4).values.eraseDups) =
  [[7], [7], [7], [7], [7, 9]]
#guard rows (localState .optimized lateRelease 4 4).layer = [([1, 0, 2, 3], 9)]
#guard sent .optimized lateRelease 5 4 = []
#guard ([.ordinary, Mode.optimized].all fun m =>
  ([0, 1, 2, 3, 4, 5].map (observe m lateRelease 4)) == [none, none, none, none, some 0, some 0])

-- Boundary cases include actual self-deliveries and an old honest root
-- replayed through two faulty ports back to the only honest observer.
#guard faulty oneHonest = [0, 1]
#guard rows (sent .optimized oneHonest 3 2) = [([1, 0, 2], 9)]
#guard rows (localState .optimized oneHonest 3 2).layer = [([2, 1, 0], 7), ([1, 0, 2], 9)]
#guard ([.ordinary, Mode.optimized].all fun m =>
  [0, 1].all fun q => observe m noFaults q 0 == none && observe m noFaults q 1 == some 0)
#guard ([.ordinary, Mode.optimized].all fun m =>
  observe m solo 0 0 == none && observe m solo 0 1 == some 7 && observe m solo 0 100 == some 7)
#guard rows (sent .ordinary solo 1 0) = [([0], 7)]
#guard sent .ordinary solo 2 0 = []
#guard ([.ordinary, Mode.optimized].all fun m =>
  observe m oneHonest 2 2 == none && observe m oneHonest 2 3 == some 0)

#print axioms local_zero
#print axioms older_succ
#print axioms layer_iff
#print axioms sent_iff
#print axioms valid_iff
#print axioms layer_valid
#print axioms lookup_retained
#print axioms value_iff_lookup
#print axioms logged_iff
#print axioms sent_valid
#print axioms broadcast_received
#print axioms exact_prefix_emitted
#print axioms slot_retained
#print axioms honest_root_received
#print axioms optimized_relay_choice
#print axioms optimized_relay_once
#print axioms conflict_spreads
#print axioms common_root_cases
#print axioms default_of_conflict
#print axioms agreement
#print axioms admissible_execution
#print axioms stock_in_supply
#print axioms slot_supplied
#print axioms singleton_validity
#print axioms observe_before
#print axioms observe_from
#print axioms observations_agree
#print axioms unanimous_admitted
#print axioms equivocation_admitted
#print axioms unanimous_stock
#print axioms unanimous_observation
#print axioms equivocation_decision

end DistributedAlgorithms.SourceSignedEIG.Checks
