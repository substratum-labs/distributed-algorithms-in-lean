import DistributedAlgorithms.SharedMemory.BGSnapshotProgress
import DistributedAlgorithms.SharedMemory.BGSnapshotReplay
import DistributedAlgorithms.SharedMemory.SnapshotSetAgreement

namespace DistributedAlgorithms.SharedMemory.BGSnapshotSimulation

open ReadWriteWaitFree (Schedule Cofinal)
open SnapshotToWeaklySynchronous

variable {n k : Nat} {Local Shared V : Type}
variable (T : SnapshotProgram n V Local Shared V) (hn : 0 < n)
variable (u : Fin (k + 1) → V) (σ : Schedule (k + 1))

/-- Interface between the virtual replay proofs and the contract reduction. -/
structure LegalReplay where
  inputs : Fin n → V
  steps : Schedule n
  proposed : ∀ j, ∃ p, u p = inputs j
  observation : ∀ t, ∃ bound, ∀ p v, EmittedDecision.mk p v ∈ (runAt T hn u σ t).decisions →
    ∃ j, EmittedDecision.mk j v ∈ (snapshotRun T (SnapshotConfig.init T inputs) (Schedule.take steps bound)).decisions
  cofinal : ∀ p j,
    (∀ rank, ∃ t, rank ≤ virtualRank ((runAt T hn u σ t).state p |>.vstate j)) → Cofinal steps j
  provenance : ∀ t j v, EmittedDecision.mk j v ∈
      (snapshotRun T (SnapshotConfig.init T inputs) (Schedule.take steps t)).decisions →
    ∃ s idx wc st next, VirtReplay T (runAt T hn u σ s) j idx st wc ∧ T.op j st = .decide v next

theorem exists_unblocked_actor (hsize : k < n) (S : Finset (Fin n)) (few : S.card ≤ k) :
    ∃ i, i ∉ S := by
  classical
  by_contra h
  push Not at h
  have covers : S = Finset.univ := Finset.eq_univ_of_forall h
  rw [covers, Finset.card_univ, Fintype.card_fin] at few
  omega

/-- A population reduction from a legal virtual replay of the BG simulator. -/
theorem bg_solution_of_replay (hsize : k < n)
    (noNoop : ∀ j st, T.op j st ≠ .noop)
    (sol : SnapshotSolution T k)
    (replay : ∀ (u : Fin (k+1) → V) (σ : Schedule (k+1)), Nonempty (LegalReplay T hn u σ)) :
    SnapshotSolution (bgSimProgram (k := k) T hn) k := by
  constructor
  · intro u actors
    let σ : Schedule (k+1) := Schedule.prepend actors (Schedule.const ⟨0, Nat.zero_lt_succ k⟩)
    obtain ⟨r⟩ := replay u σ
    obtain ⟨bound, trace⟩ := r.observation actors.length
    obtain ⟨valid, count, sources, observed⟩ := sol.safety r.inputs (Schedule.take r.steps bound)
    refine ⟨valid, count, ?_, ?_⟩
    · intro v h
      obtain ⟨j, eq⟩ := sources v h
      obtain ⟨p, earlier⟩ := r.proposed j
      exact ⟨p, earlier.trans eq⟩
    · intro p v appears
      have take_eq : Schedule.take σ actors.length = actors := Schedule.take_prepend_length actors _
      have mem : EmittedDecision.mk p v ∈ (runAt T hn u σ actors.length).decisions := by
        unfold runAt
        rw [take_eq]
        exact appears
      obtain ⟨j, real⟩ := trace p v mem
      exact observed j v real
  · intro u σ stopped few active p cof
    obtain ⟨blocked, count, safe⟩ := runAt_bounded_permanent_blocks T hn u σ stopped few active
    obtain ⟨r⟩ := replay u σ
    have rank (j : Fin n) (hj : j ∉ blocked) :=
      runAt_virtualRank_unbounded T hn u σ p cof j noNoop
        (fun key hkey => safe key (hkey ▸ hj))
    have correct : ∀ j, j ∉ blocked → Cofinal r.steps j :=
      fun j hj => r.cofinal p j (rank j hj)
    obtain ⟨j, good⟩ := exists_unblocked_actor hsize blocked count
    obtain ⟨b, v, dec⟩ := sol.progress r.inputs r.steps blocked count correct j (correct j good)
    obtain ⟨t, idx, wc, st, next, proof, op⟩ := r.provenance b j v dec
    exact runAt_decision_from_virtual T hn u σ p j (rank j good) proof op

/-- Every infinite physical schedule produces arbitrarily many virtual operations
when the simulated population exceeds the crash budget. -/
theorem exists_unbounded_virtual_actor (hsize : k < n)
    (noNoop : ∀ j st, T.op j st ≠ .noop) :
    ∃ p j, ∀ rank, ∃ t, rank ≤ virtualRank ((runAt T hn u σ t).state p |>.vstate j) := by
  obtain ⟨p, cof⟩ := ReadWriteWaitFree.exists_cofinal σ
  let stopped := (Finset.univ : Finset (Fin (k+1))).erase p
  have few : stopped.card ≤ k := by simp [stopped, Finset.card_erase_of_mem]
  have active (q : Fin (k+1)) (hq : q ∉ stopped) : Cofinal σ q := by
    have same : q = p := by simpa [stopped] using hq
    exact same.symm ▸ cof
  obtain ⟨blocked, count, safe⟩ := runAt_bounded_permanent_blocks T hn u σ stopped few active
  obtain ⟨j, hj⟩ := exists_unblocked_actor hsize blocked count
  exact ⟨p, j, runAt_virtualRank_unbounded T hn u σ p cof j noNoop (fun key eq => safe key (eq ▸ hj))⟩


open BGSnapshotReplay

private theorem prefixSched_eq_take {m : Nat} (σ : Schedule m) (t : Nat) :
    prefixSched σ t = Schedule.take σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [prefixSched_succ, ih]
      rfl

private theorem runCfg_eq_runAt (t : Nat) :
    runCfg T hn u σ t = runAt T hn u σ t := by
  unfold runCfg runAt
  rw [prefixSched_eq_take]

private theorem completed_of_unboundedRank (p : Fin (k+1)) (j : Fin n)
    (unbounded : ∀ rank, ∃ t, rank ≤ virtualRank ((runAt T hn u σ t).state p |>.vstate j))
    (s : Nat) : IsCompleted T hn u σ j s := by
  obtain ⟨t, big⟩ := unbounded (s+2)
  rw [← runCfg_eq_runAt T hn u σ t] at big
  cases state : ((runCfg T hn u σ t).state p).vstate j with
  | uninitialized => simp [state, virtualRank] at big
  | running vlocal idx wc =>
      refine ⟨t, p, vlocal, idx, wc, state, ?_⟩
      simp only [state, virtualRank] at big
      omega

private theorem infinite_completed_of_unbounded (hsize : k < n)
    (noNoop : ∀ j st, T.op j st ≠ .noop) :
    Infinite (CompletedEvent T hn u σ) := by
  obtain ⟨p, j, unbounded⟩ := exists_unbounded_virtual_actor T hn u σ hsize noNoop
  exact Infinite.of_injective
    (fun s : Nat => (⟨(j,s), completed_of_unboundedRank T hn u σ p j unbounded s⟩ :
      CompletedEvent T hn u σ))
    (fun _ _ h => congrArg (fun e : CompletedEvent T hn u σ => e.1.2) h)

/-- Coherent canonical virtual replay for every physical simulator schedule. -/
noncomputable def legalReplay (hsize : k < n)
    (noNoop : ∀ j st, T.op j st ≠ .noop) : LegalReplay T hn u σ := by
  let wins := leastCommittedSlotVal (k+1) (AgreementVal n k V Shared)
  let infinite := infinite_completed_of_unbounded T hn u σ hsize noNoop
  letI := completedEventLinearOrder T hn wins u σ
  let enum := eventEnum T hn wins u σ infinite
  let sched := virtSchedule T hn wins u σ infinite
  refine ⟨virtInput T hn u σ, sched, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨p, v⟩ := virtInput_mem_physical T hn wins u σ j
    exact ⟨p, v.symm⟩
  · have time_ge (r : Nat) : r ≤ canonTime T hn wins u σ (enum r) := by
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
          have order : enum r < enum (r+1) := enum.lt_iff_lt.mpr (Nat.lt_succ_self r)
          have grow : canonTime T hn wins u σ (enum r) < canonTime T hn wins u σ (enum (r+1)) := order
          omega
    intro t
    refine ⟨t, ?_⟩
    intro p v physically
    rw [← runCfg_eq_runAt T hn u σ t] at physically
    obtain ⟨j, dec⟩ := physical_decision_in_virtCfgAt T hn wins u σ t physically
    obtain ⟨s, completed, ht, localState, next, wc, witness, op⟩ :=
      (virtCfgAt_decisions_mem T hn wins u σ t ⟨j,v⟩).mp dec
    refine ⟨j, ?_⟩
    rw [← prefixSched_eq_take, virtSchedule_replay_eq T hn wins u σ infinite t]
    exact (virtCfgAt_decisions_mem T hn wins u σ _ ⟨j,v⟩).mpr
      ⟨s, completed, ht.trans_le (time_ge t), localState, next, wc, witness, op⟩
  · intro p j unbounded
    exact (virtSchedule_cofinal_iff_unbounded T hn wins u σ infinite j).mpr
      (completed_of_unboundedRank T hn u σ p j unbounded)
  · intro m j v decided
    rw [← prefixSched_eq_take, virtSchedule_replay_eq T hn wins u σ infinite m] at decided
    obtain ⟨s, completed, before, st, next, wc, ⟨t, replay⟩, op⟩ :=
      (virtCfgAt_decisions_mem T hn wins u σ _ ⟨j,v⟩).mp decided
    rw [runCfg_eq_runAt T hn u σ t] at replay
    exact ⟨t, s, wc, st, next, replay, op⟩

/-- A protocol that tolerates k stopping failures in a larger snapshot population
would do so with k+1 simulators. -/
theorem bg_snapshot_reduction (hsize : k < n) (noNoop : ∀ j st, T.op j st ≠ .noop)
    (sol : SnapshotSolution T k) : SnapshotSolution (bgSimProgram (k := k) T hn) k :=
  bg_solution_of_replay T hn hsize noNoop sol (fun u σ => ⟨legalReplay T hn u σ hsize noNoop⟩)

end DistributedAlgorithms.SharedMemory.BGSnapshotSimulation
