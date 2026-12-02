import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

namespace DistributedAlgorithms.SharedMemory.SplitRegisterAgreement.Checks

open IOA

-- An ordinary register can hold either Boolean, including its initial value.
example (x : Bool) : (register Bool false).apply .read x = (.value x, x) := rfl
example (x y : Bool) : (register Bool false).apply (.write y) x = (.ack, y) := rfl

-- A datum may itself be none. Reading that datum takes the known-value branch.
example (p : Local (Option Nat)) :
    afterRead p (some none) = ⟨.decide, p.input, some none⟩ := rfl

-- A deterministic cell can be coupled to a genuinely nondeterministic reader.
private def choiceReader : AccessRule (register Nat 0) Nat where
  invocation := .read
  ready p := p = 2
  next p r q := r = .value q ∨ q = p
  total p _ _ := ⟨p, Or.inr rfl⟩

example : choiceReader.ready 2 ∧ choiceReader.outcome 2 (7 : Nat) 7 (7 : Nat) ∧
    choiceReader.outcome 2 (7 : Nat) 2 (7 : Nat) :=
  ⟨rfl, ⟨Or.inl rfl, rfl⟩, ⟨Or.inr rfl, rfl⟩⟩

private def firstInput : State 2 Nat := update start 0 ⟨.read, some 4, none⟩ none
private def saved := update firstInput 0 ⟨.write, some 4, some 4⟩ none
private def overwritten := update saved 0 ⟨.write, some 9, some 4⟩ none
private def stored := update overwritten 0 ⟨.decide, some 9, some 4⟩ (some 9)
private def firstDone := update stored 0 ⟨.done, some 9, some 4⟩ (some 9)
private def secondInput := update firstDone 1 ⟨.read, some 7, none⟩ (some 9)
private def known := update secondInput 1 ⟨.decide, some 7, some 9⟩ (some 9)
private def bothDone := update known 1 ⟨.done, some 7, some 9⟩ (some 9)

/-- The first process saves 4 and writes 9. The second sees the known 9 on
its first read and immediately becomes able to decide it. -/
theorem overwrite_and_known : InitialExecution (system 2 Nat) start
    [init 0 4, read 0, init 0 9, write 0 9, decide 0 4, init 1 7, read 1, decide 1 9] bothDone := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  exact .cons (init_step start 0 4) <| .cons (read_step firstInput 0 rfl) <|
    .cons (init_step saved 0 9) <| .cons (write_step overwritten 0 9 rfl rfl) <|
    .cons (decide_step stored 0 4 rfl rfl) <| .cons (init_step firstDone 1 7) <|
    .cons (read_step secondInput 1 rfl) <| .cons (decide_step known 1 9 rfl rfl) (.nil _)

-- Changing the write argument to the saved output or deciding the written value is illegal.
example (t : State 2 Nat) : ¬ (system 2 Nat).step overwritten (write 0 4) t :=
  fun st => (by decide : some 9 ≠ some 4) st.2.1.1.2

example (t : State 2 Nat) : ¬ (system 2 Nat).step stored (decide 0 9) t :=
  fun st => (by decide : some 4 ≠ some 9) st.2.1.1.2.1

example (t : State 2 Nat) : ¬ (system 2 Nat).step known (write 1 7) t :=
  fun st => Phase.noConfusion st.2.1.1.1

-- These constraints apply to every allowed successor, including at unreachable states.
example {n V} {s t : State n V} {i : Fin n} {v : V} (hx : s.heap () = some v)
    (st : (system n V).step s (read i) t) :
    t.proc i = ⟨.decide, (s.proc i).input, some v⟩ ∧ t.heap () = some v := by
  have effect : t.proc i = afterRead (s.proc i) (s.heap ()) ∧ t.heap () = s.heap () :=
    st.2.1.2.1
  rw [hx] at effect
  exact effect

example {n V} {s t : State n V} {i : Fin n} {v : V}
    (st : (system n V).step s (write i v) t) :
    (s.proc i).input = some v ∧ t.heap () = some v ∧
      t.proc i = { s.proc i with phase := .decide } :=
  ⟨st.2.1.1.2, st.2.1.2.1.2, st.2.1.2.1.1.2⟩

-- Overwriting the input in read, decide and done preserves the phase and output.
example : receive (firstInput.proc 0) 11 = ⟨.read, some 11, none⟩ ∧
    receive (stored.proc 0) 12 = ⟨.decide, some 12, some 4⟩ ∧
    receive (bothDone.proc 0) 13 = ⟨.done, some 13, some 4⟩ := ⟨rfl, rfl, rfl⟩

example : trace (system 2 Nat) (schedule 4 9) =
    [init 0 4, init 1 9, decide 0 4, decide 1 9] := rfl

example : ¬ ∀ w, FiniteTrace (system 2 Nat) w → Agrees w :=
  fun h => reachable_disagreement.2.2 (h _ reachable_disagreement.2.1)

example : ¬ FiniteTrace (AtomicFirstAgreement.system (n := 2) (V := Nat))
    [.init 0 4, .init 1 9, .decide 0 4, .decide 1 9] := atomic_excludes_trace (by decide)

-- Reading misses the empty-cell update. Writing the process's input misses
-- the occupied-cell update, even though it matches the empty-cell update.
example : ∃ empty full : AtomicFirstAgreement.State 2 Nat,
    empty.x = none ∧ full.x = some 9 ∧ full.proc 0 = empty.proc 0 ∧
    ((cell Nat).apply .read empty.x).2 ≠ (AtomicFirstAgreement.access empty 0).x ∧
    ((cell Nat).apply (.write (full.proc 0).input) full.x).2 ≠ (AtomicFirstAgreement.access full 0).x := by
  obtain ⟨empty, full, _, _, he, hf, _, same, mismatch⟩ :=
    single_invocation_mismatch (by decide : (4 : Nat) ≠ 9)
  refine ⟨empty, full, he, hf, same, ?_, ?_⟩
  · intro matchesEmpty
    apply mismatch (fun _ => .read)
    exact ⟨matchesEmpty, by simp [cell, register, AtomicFirstAgreement.access, hf]⟩
  · intro matchesFull
    apply mismatch (fun p => .write p.input)
    exact ⟨by simp [cell, register, AtomicFirstAgreement.access, he], matchesFull⟩

#print axioms AccessRule.enabled_iff
#print axioms access_enabled_iff
#print axioms init_step
#print axioms read_step
#print axioms write_step
#print axioms decide_step
#print axioms initialized_execution
#print axioms visible_trace
#print axioms disagreement
#print axioms reachable_disagreement
#print axioms atomic_excludes_trace
#print axioms single_invocation_mismatch
#print axioms overwrite_and_known

end DistributedAlgorithms.SharedMemory.SplitRegisterAgreement.Checks
