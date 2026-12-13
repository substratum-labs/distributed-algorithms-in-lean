import DistributedAlgorithms.IOA.AsyncCrashMajorityApproximation

open DistributedAlgorithms.IOA.CrashMajorityApproximation

#print axioms midpoint_bounds
#print axioms midpoint_sub_le
#print axioms Protocol.broadcast_provenance
#print axioms Protocol.earlier_broadcast
#print axioms Protocol.diameter
#print axioms Protocol.later_close
#print axioms Protocol.output_iff
#print axioms Protocol.valid
#print axioms Protocol.agreement
#print axioms Protocol.integrity
#print axioms Protocol.terminates
#print axioms Protocol.solves_approximate_agreement

/-- Three actors with one crash are covered by strict majority resilience. -/
noncomputable example (net : DistributedAlgorithms.IOA.CrashApproximation.Network 3)
    (input : Fin 3 → ℝ) : Protocol 3 1 :=
  ⟨net, by decide, input, 1, by norm_num⟩

/-- Singleton waiting sets can be disjoint at the half-population boundary. -/
example :
    midpoint (m := 1) (by decide) (fun _ => (1 : ℝ)) -
      midpoint (m := 1) (by decide) (fun _ => (0 : ℝ)) > (1 - 0) / 2 := by
  norm_num [midpoint, DistributedAlgorithms.ConvergeApproxAgreement.ranked]

/-- No output can be observed without an actual broadcast at that time. -/
example {n f : ℕ} (P : Protocol n f) (q : Fin n) (t : ℕ)
    (absent : ∀ r, (P.frame r).time q ≠ some t) : P.output q t = none := by
  cases h : P.output q t with
  | none => rfl
  | some v =>
    obtain ⟨r, _, _, sent, _⟩ := P.output_iff.mp h
    exact (absent r sent).elim

/-- At the initial diameter bound, the center zero cannot yet certify. -/
example (epsilon : ℝ) : ¬ Protocol.Certified epsilon 0 (Protocol.radius 0) := by
  intro h
  have left := h.1.1
  norm_num [Protocol.radius] at left
