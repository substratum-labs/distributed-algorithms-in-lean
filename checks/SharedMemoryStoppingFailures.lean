import DistributedAlgorithms.SharedMemory.StoppingFailures

namespace DistributedAlgorithms.SharedMemory.StoppingFailures.Checks

open IOA LocalReplay

variable {n : Nat} {M : Signature n} (R : Rules M) (I : LaterInput M)

/-- The environment can choose arbitrary payloads on both the first and the
repeated stop. The product frames peers, storage and users on each step. -/
example (s : State M × Users M) (i : Fin n) (p q : M.Proc i) :
    (withUsers R I).role (.stop i) = .input ∧
    ∃ t u, (withUsers R I).step s (.stop i) t ∧ (withUsers R I).step t (.stop i) u ∧
      t.1.data.proc i = p ∧ u.1.data.proc i = q ∧ u.1.stopped i = true ∧
      u.1.data.heap = s.1.data.heap ∧ u.2 = s.2 ∧
      ∀ j, j ≠ i → u.1.data.proc j = s.1.data.proc j ∧ u.1.stopped j = s.1.stopped j := by
  let t := (halt s.1 i p, s.2)
  let u := (halt t.1 i q, t.2)
  have present : Role.input ≠ .absent := by decide
  have ht : (withUsers R I).step s (.stop i) t := ⟨present, ⟨p, rfl⟩, rfl⟩
  have hu : (withUsers R I).step t (.stop i) u := ⟨present, ⟨q, rfl⟩, rfl⟩
  obtain ⟨_, heap₁, users₁, peers₁⟩ := stop_frame R I ht
  obtain ⟨off, heap₂, users₂, peers₂⟩ := stop_frame R I hu
  refine ⟨rfl, t, u, ht, hu, Function.update_self .., Function.update_self .., off,
    heap₂.trans heap₁, users₂.trans users₁, ?_⟩
  intro j ne
  exact ⟨(peers₂ j ne).1.trans (peers₁ j ne).1, (peers₂ j ne).2.trans (peers₁ j ne).2⟩

/-- Every ordinary process input is receptive after every choice of stop payload. -/
example (s : State M) (i : Fin n) (p : M.Proc i) (b : M.Port i .input) :
    ∃ t, (system R I).step (halt s i p) (.ordinary ⟨i, .port .input b⟩) t :=
  (system R I).input_enabled _ _ rfl

/-- At the same reachable boundary the later handler may keep false or record
true. Process 0 cannot read even though its local phase is read. -/
example :
    let s := Example.halted
    let a := Action.ordinary (SplitRegisterAgreement.init 0 true)
    Example.algorithm.step s a s ∧ Example.algorithm.step s a Example.delivered ∧
    ∀ t, ¬ Example.algorithm.step Example.delivered (.ordinary (SplitRegisterAgreement.read 0)) t := by
  dsimp only
  refine ⟨⟨rfl, ?_⟩, changing_input_peer_access.2.2.1, ?_⟩
  · exact ⟨Or.inl rfl, rfl, fun _ _ => rfl⟩
  · intro t
    exact no_controlled_step Example.rules Example.handler rfl (Or.inr rfl)

open Example in
/-- Match the read on either side of the changing stop. The two successors
agree on the reader's view and retain different process-0 payloads. -/
example :
    let a := SplitRegisterAgreement.read (V := Bool) (1 : Fin 2)
    ∃ t u, algorithm.step ready (.ordinary a) t ∧ algorithm.step halted (.ordinary a) u ∧
      peerView 1 t = peerView 1 u ∧ (t.data.proc 0).input ≠ (u.data.proc 0).input := by
  let a := SplitRegisterAgreement.read (V := Bool) (1 : Fin 2)
  have read := SplitRegisterAgreement.read_step ready.data 1 (by rfl)
  obtain ⟨q, hq⟩ : ∃ q, (LocalReplay.system rules).step ready.data a q := ⟨_, read⟩
  let t : State sig := ⟨q, ready.stopped⟩
  have ht := (live_step_iff rules handler (s := ready) (t := t) (a := a) rfl).2 ⟨rfl, hq⟩
  obtain ⟨u, hu, view⟩ := (peer_opportunity rules handler changing_input_peer_access.2.1
    a (by decide) (peerView 1 t)).1 ⟨t, ht, rfl⟩
  have frame := ((live_step_iff rules handler rfl).1 hu).2.2.2
  refine ⟨t, u, ht, hu, view.symm, ?_⟩
  change (q.proc 0).input ≠ (u.data.proc 0).input
  rw [hq.2.2 0 (by decide), frame 0 (by decide)]
  decide

/-- An existing task keeps exactly its ordinary members. Stops belong to none. -/
example (P : TaskPartition (LocalReplay.system R)) (c : P.Task) (a : LocalReplay.Action M)
    (i : Fin n) : ((liftTasks R I P).member c (.ordinary a) ↔ P.member c a) ∧
      ¬ (liftTasks R I P).member c (.stop i) := ⟨Iff.rfl, id⟩

#print axioms liftTasks
#print axioms system
#print axioms withUsers
#print axioms live_step_iff
#print axioms stop_frame
#print axioms stop_sets
#print axioms stop_other
#print axioms peer_opportunity
#print axioms stopped_step
#print axioms no_controlled_step
#print axioms task_disabled
#print axioms stopped_after_stop
#print axioms no_controlled_after_stop
#print axioms tasks_disabled_after_stop
#print axioms closed_tasks_disabled_after_stop
#print axioms changing_input_peer_access

end DistributedAlgorithms.SharedMemory.StoppingFailures.Checks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mod := `DistributedAlgorithms.SharedMemory.StoppingFailures
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == mod do continue
    if info matches .axiomInfo _ then throwError "unexpected axiom {name}"
    unless info matches .thmInfo _ do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if count == 0 then throwError "no theorems found in {mod}"
  IO.println s!"Audited {count} theorem declarations in {mod}."
