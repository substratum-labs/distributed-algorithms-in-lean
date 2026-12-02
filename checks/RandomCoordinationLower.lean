import DistributedAlgorithms.CoordinationOptimality
open DistributedAlgorithms DistributedAlgorithms.RandomCoordinationLower
open DistributedAlgorithms.Synchronous

-- A one-round, one-tape strong-veto experiment must have a bad tape.
example (e : Experiment 2 1 S M) (hh : e.horizon = 1)
    (hv : Veto e) (hs : Reliable e) : ∃ i m, badCount e i m = 1 := by
  obtain ⟨i,m,h⟩ := veto_fixed_world e (by decide) hv hs
  have upper := badCount_le e i m
  refine ⟨i,m,?_⟩
  simp [hh] at h
  omega

-- A deterministic one-tape protocol cannot avoid disagreement even with weak validity.
example (e : Experiment 2 1 S M) (hv : WeakValid e) (hs : Reliable e) :
    ∃ i m, badCount e i m = 1 := by
  obtain ⟨i,m,h⟩ := weak_fixed_world e (by decide) hv hs
  have upper := badCount_le e i m
  refine ⟨i,m,?_⟩
  by_cases hz : badCount e i m = 0
  · simp [hz] at h
  · omega

-- Non-dividing sample sizes retain their integer rounding; three nodes are allowed.
example (e : Experiment 3 5 S M) (hh : e.horizon = 2)
    (hv : Veto e) (hs : Reliable e) : ∃ i m, 3 ≤ badCount e i m := by
  obtain ⟨i,m,h⟩ := veto_fixed_world e (by decide) hv hs
  refine ⟨i,m,?_⟩
  simp [hh] at h
  omega

-- One node is excluded by the cardinality hypothesis.
example : ¬ 2 ≤ 1 := by decide

def ownProtocol : Protocol 2 Bool Bool Unit where
  edge := fun _ _ => false
  init := fun _ b => b
  send := fun _ _ _ => none
  update := fun _ s _ => s

def ownExperiment : Experiment 2 1 Bool Unit where
  protocol := fun _ => ownProtocol
  output := fun _ _ s => s
  horizon := 0

def coupledTapes : Experiment 2 2 Bool Unit where
  protocol := fun _ => ownProtocol
  output := fun coin _ _ => coin == 1
  horizon := 0

example (v : Fin 2) : vote coupledTapes (fun _ => false) Omission.allBlocked 0 v = false := by rfl
example (v : Fin 2) : vote coupledTapes (fun _ => false) Omission.allBlocked 1 v = true := by rfl

example : WeakValid ownExperiment := by intro m c v; rfl
example : Reliable ownExperiment := by intro c v; rfl
example : ¬ Veto ownExperiment := by
  intro h
  have := h (fun v => v == 0) Omission.allBlocked 0 0 1 (by decide)
  contradiction

example : ¬ Reliable (⟨fun _ : Fin 1 => ownProtocol, fun _ _ _ => false, 0⟩ :
    Experiment 2 1 Bool Unit) := by
  intro h
  have := h 0 0
  contradiction

example : RandomCoordination.disagreementProbability 3 (by decide) (fun _ => true)
    (RandomCoordination.lastOneWay 3) = 1 / 3 := by
  exact RandomCoordination.tight_disagreement_probability 3 (by decide)

#print axioms weak_disagreement_lower
#print axioms veto_disagreement_lower
#print axioms weak_fixed_world
#print axioms veto_fixed_world
#print axioms threshold_badCount
#print axioms threshold_optimal

#print axioms weak_probability_lower
#print axioms veto_probability_lower
#print axioms network_threshold_optimal

-- For three nodes the attaining input and recipient mask are fixed across all three tapes.
example : badCount (completeThreshold 3 3) (fun _ => true)
    (NetworkRandomCoordination.lastTo 3 (1 : Fin 3)) = 1 := by decide
example (edge : Fin 1 → Fin 1 → Bool) :
    let e : Experiment 1 3 Bool Unit := ⟨fun _ => NetworkCoordination.singletonProtocol edge,
      fun _ _ state => state, 2⟩
    Reliable e ∧ Veto e ∧ ∀ x m, badCount e x m = 0 := by
  dsimp only
  refine ⟨fun c v => NetworkCoordination.singleton_run _ _ _ _ _, ?_, ?_⟩
  · intro x m c v w zero
    have same : v = w := Subsingleton.elim _ _
    subst w
    exact (NetworkCoordination.singleton_run _ _ _ _ _).trans zero
  · intro x m
    have none (c : Fin 3) : bad (⟨fun _ => NetworkCoordination.singletonProtocol edge,
        fun _ _ state => state, 2⟩ : Experiment 1 3 Bool Unit) x m c = false := by
      simp [bad]
    simp [badCount,none,List.filter_eq_nil_iff.mpr]
