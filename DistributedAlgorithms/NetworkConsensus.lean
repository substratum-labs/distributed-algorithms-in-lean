import DistributedAlgorithms.ByzantineWhole
import DistributedAlgorithms.NetworkSimulation
import DistributedAlgorithms.VertexConnectivity

/-! Concrete whole-packet binary EIG and the §6.5 graph-solvability slice.
The supplied-route algorithm is executable. Menger choice is confined to the
separate graph-existence construction. The final existential ranges over
`Type` (universe zero); the imported necessity theorem is universe-polymorphic.
No claim of finite lifetime traffic is made: deeper levels may keep updating. -/
namespace DistributedAlgorithms.NetworkConsensus

open ByzantineLower ByzantineTree ByzantineConnectivity

variable {n f : Nat}

abbrev Tree (n : Nat) := List (Fin n) → Option Bool
abbrev Message (n : Nat) := StoppingTree.Bundle n Bool

/-- A finite Boolean packet has decidable equality, unlike the local tree. -/
example : DecidableEq (Message n) := inferInstance

def eigInit (_q : Fin n) (bit : Bool) : Tree n :=
  fun label => if label = [] then some bit else none

/-- Only the newly admissible level changes. Self is a local parent copy;
remote reports are parsed as whole packets from the actual authenticated port.
Neither this rule nor send/decide has access to a good mask or a global state. -/
def eigNext (q : Fin n) (t : Nat) (oldTree : Tree n)
    (received : Fin n → Option (Message n)) : Tree n := fun label =>
  if label.length = t + 1 ∧ label.Nodup then
    match label.getLast? with
    | none => none
    | some p => if p = q then oldTree label.dropLast
      else wholeLookup t p (received p) label.dropLast
  else oldTree label

/-- The interface permits recipient-dependent sends; EIG itself broadcasts
one finite packet. Resolution always uses depth f+1 and the same default d. -/
def eigProtocol (d : Bool) (f : Nat) : Protocol n (Tree n) (Message n) where
  init := eigInit
  send p _q t oldTree := some (honestBundle t p oldTree)
  next := eigNext
  decide _q t tree := if f + 1 ≤ t then
    some (resolve (fun label => (tree label).getD d) d (f + 1) []) else none

/-- wholeHistory orders receiver before sender; Run orders sender before
receiver. This is analytical replay of the actual transcript. -/
def wholeWire (r : Run n (Message n)) : Nat → Fin n → Fin n → Option (Message n) :=
  fun t receiver sender => r.faultyWire t sender receiver

/-- Operational correspondence at every label, without any budget or delivery
premise. Faulty ghost trees are deliberately outside this statement. -/
theorem state_eq_wholeHistory (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) (label : List (Fin n)) :
    state (eigProtocol d f) r t q label =
      wholeHistory r.input r.good (wholeWire r) t q label := by
  induction t generalizing q label with
  | zero => rfl
  | succ t ih =>
    change eigNext q t (state (eigProtocol d f) r t q)
      (inbox (eigProtocol d f) r t (state (eigProtocol d f) r t) q) label = _
    unfold eigNext wholeHistory
    split
    · cases last : label.getLast? with
      | none => rfl
      | some p =>
        by_cases self : p = q
        · subst p
          simpa [hq] using ih q hq label.dropLast
        · cases good : r.good p with
          | false => simp [self, good, inbox, wholeWire]
          | true =>
            have tree := funext (ih p good)
            simp only [inbox, self, good, Bool.true_and, beq_iff_eq, ↓reduceIte]
            exact congrArg (fun a : Tree n =>
              wholeLookup t p (some (honestBundle t p a)) label.dropLast) tree
    · exact ih q hq label

/-- Already-written labels are retained, for every local tree and inbox. -/
theorem eigNext_prefix (q : Fin n) (t : Nat) (tree : Tree n)
    (received : Fin n → Option (Message n)) (label : List (Fin n))
    (short : label.length ≤ t) : eigNext q t tree received label = tree label := by
  have inactive : ¬ (label.length = t + 1 ∧ label.Nodup) := by omega
  simp only [eigNext, inactive, ite_false]

/-- Prefix stability is a property of the actual transition, even at ghosts.
It does not assume agreement, wholeHistory equality, or a fault budget. -/
theorem state_prefix_stable (d : Bool) (f : Nat) (r : Run n (Message n))
    (R t : Nat) (late : R ≤ t) (q : Fin n) (label : List (Fin n))
    (short : label.length ≤ R) :
    state (eigProtocol d f) r t q label = state (eigProtocol d f) r R q label := by
  induction t, late using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [state_succ]
    change eigNext q t _ _ label = _
    rw [eigNext_prefix q t _ _ label (Nat.le_trans short ht)]
    exact ih

/-- Resolution of height h at path uses only labels of length at most
path.length+h. This lemma needs no admissibility assumption on the path. -/
theorem resolve_prefix_congr (a b : List (Fin n) → Bool) (d : Bool) (R h : Nat)
    (same : ∀ label, label.length ≤ R → a label = b label)
    (path : List (Fin n)) (bound : path.length + h ≤ R) :
    resolve a d h path = resolve b d h path := by
  induction h generalizing path with
  | zero => exact same path (by simpa using bound)
  | succ h ih =>
    simp only [resolve]
    apply congrArg (fun values => vote path values d)
    funext p
    apply ih
    simp only [List.length_append, List.length_singleton]
    omega

/-- Later irrelevant levels cannot change the fixed-depth decision. -/
theorem resolve_eq_deadline (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (late : f + 1 ≤ t) (q : Fin n) :
    resolve (fun label => (state (eigProtocol d f) r t q label).getD d) d (f + 1) [] =
      resolve (fun label => (state (eigProtocol d f) r (f + 1) q label).getD d)
        d (f + 1) [] := by
  apply resolve_prefix_congr _ _ d (f + 1) (f + 1) _ [] (by simp)
  intro label short
  rw [state_prefix_stable d f r (f + 1) t late q label short]

/-- Exact persistent observation, at every virtual boundary. -/
theorem observe_eq_wholeObserve (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (eigProtocol d f) r t q =
      wholeObserve d f t r.input r.good (wholeWire r) q := by
  change (if f + 1 ≤ t then some (resolve _ d (f + 1) []) else none) = _
  by_cases late : f + 1 ≤ t
  · simp only [late, ite_true]
    rw [resolve_eq_deadline d f r t late q]
    have tree := funext (state_eq_wholeHistory d f r (f + 1) q hq)
    simp only [wholeObserve, late, ite_true, wholeDecision, tree]
  · simp only [late, ite_false, wholeObserve]

/-- The count used by whole_agreement is exactly Run.faultCount. -/
theorem faultCount_eq_wholeBudget (r : Run n (Message n)) :
    faultCount r = ((List.finRange n).filter fun p => !(r.good p)).length :=
  List.countP_eq_length_filter

theorem observe_before (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (early : t < f + 1) (q : Fin n) :
    observe (eigProtocol d f) r t q = none := by
  simp only [ByzantineLower.observe, eigProtocol, Nat.not_le_of_gt early, ite_false]

theorem observe_after (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (late : f + 1 ≤ t) (q : Fin n) (hq : r.good q = true) :
    observe (eigProtocol d f) r t q =
      some (wholeDecision d f r.input r.good (wholeWire r) q) := by
  rw [observe_eq_wholeObserve d f r t q hq]
  simp only [wholeObserve, late, ite_true]

theorem observe_persistent (d : Bool) (f : Nat) (r : Run n (Message n))
    (t u : Nat) (ht : f + 1 ≤ t) (hu : f + 1 ≤ u)
    (q : Fin n) (hq : r.good q = true) :
    observe (eigProtocol d f) r t q = observe (eigProtocol d f) r u q := by
  rw [observe_after d f r t ht q hq, observe_after d f r u hu q hq]

/-- A decision, whenever observed, is the fixed whole-packet decision. -/
theorem observed_value (d : Bool) (f : Nat) (r : Run n (Message n))
    (t : Nat) (q : Fin n) (hq : r.good q = true) (value : Bool)
    (observed : observe (eigProtocol d f) r t q = some value) :
    value = wholeDecision d f r.input r.good (wholeWire r) q := by
  rw [observe_eq_wholeObserve d f r t q hq] at observed
  unfold wholeObserve at observed
  split at observed
  · exact (Option.some.inj observed).symm
  · contradiction

/-- Uniform deadline f+1, independently of a fault budget. -/
theorem eig_deadline (d : Bool) (f : Nat) (r : Run n (Message n)) :
    NetworkSimulation.DecidesBy (eigProtocol d f) r (f + 1) := by
  intro q hq
  exact ⟨f + 1, Nat.le_refl _, wholeDecision d f r.input r.good (wholeWire r) q,
    observe_after d f r (f + 1) (Nat.le_refl _) q hq⟩

/-- Complete-network binary agreement, including agreement between different
observation times and honest-unanimity validity at every actual decision. -/
theorem eig_solves (d : Bool) (f : Nat) (size : 3 * f < n) :
    Solves (eigProtocol (n := n) d f) f := by
  intro r budget
  have wholeBudget : ((List.finRange n).filter fun p => !(r.good p)).length ≤ f := by
    rwa [← faultCount_eq_wholeBudget r]
  constructor
  · intro q hq
    exact ⟨f + 1, wholeDecision d f r.input r.good (wholeWire r) q,
      observe_after d f r (f + 1) (Nat.le_refl _) q hq⟩
  · intro value unanimous q hq t result observed
    rw [observed_value d f r t q hq result observed]
    exact whole_unanimity d f r.input r.good (wholeWire r) size wholeBudget
      value unanimous q hq
  · intro p q hp hq t u a b ha hb
    rw [observed_value d f r t p hp a ha, observed_value d f r u q hq b hb]
    exact whole_agreement d f r.input r.good (wholeWire r) size wholeBudget p q hp hq

abbrev PhysicalState (n f : Nat) := NetworkSimulation.LocalState n f (Tree n) (Message n)
abbrev PhysicalMessage (n : Nat) := List (MultiplexedTransmission.Packet (Message n))

/-- Executable graph algorithm with supplied raw finite routes. Its correctness
requires validity and internal disjointness only for distinct ordered pairs.
The compiler's payload equality instance is the finite-list Boolean instance. -/
def compiledEIG (d : Bool) (c : MultiplexedTransmission.Config n f) :
    Protocol n (PhysicalState n f) (PhysicalMessage n) :=
  NetworkSimulation.compiled (eigProtocol d f) c

theorem compiledEIG_solvesOn (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (size : 3 * f < n) : SolvesOn c.edge (compiledEIG d c) f :=
  NetworkSimulation.solvesOn (eigProtocol d f) c valid disjoint hn (eig_solves d f size)

/-- Physical observations at every macro boundary are the persistent EIG
observations of the compiler's induced virtual transcript. -/
theorem compiledEIG_observe_boundary (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (PhysicalMessage n)) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (t : Nat) (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiledEIG d c)) r (t * (n - 1)) q =
      let v := NetworkSimulation.inducedRun (eigProtocol d f) c r
      wholeObserve d f t v.input v.good (wholeWire v) q := by
  exact (NetworkSimulation.observation_boundary (eigProtocol d f) c valid disjoint
    r hn budget t q hq).trans (observe_eq_wholeObserve d f _ t q hq)

/-- An actual decision at exactly (f+1)(n-1), stronger than DecidesBy. -/
theorem compiledEIG_at_deadline (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (r : Run n (PhysicalMessage n)) (hn : 2 ≤ n) (budget : faultCount r ≤ f)
    (q : Fin n) (hq : r.good q = true) :
    observe (masked c.edge (compiledEIG d c)) r ((f + 1) * (n - 1)) q =
      let v := NetworkSimulation.inducedRun (eigProtocol d f) c r
      some (wholeDecision d f v.input v.good (wholeWire v) q) := by
  rw [compiledEIG_observe_boundary d c valid disjoint r hn budget (f + 1) q hq]
  simp only [wholeObserve, Nat.le_refl, ite_true]

theorem compiledEIG_deadline (d : Bool) (c : MultiplexedTransmission.Config n f)
    (valid : MultiplexedTransmission.Valid c)
    (disjoint : MultiplexedTransmission.InternallyDisjoint c)
    (hn : 2 ≤ n) (r : Run n (PhysicalMessage n)) (budget : faultCount r ≤ f) :
    NetworkSimulation.DecidesBy (masked c.edge (compiledEIG d c)) r
      ((f + 1) * (n - 1)) :=
  NetworkSimulation.deadline_dilation (eigProtocol d f) c valid disjoint r hn budget
    (f + 1) (eig_deadline d f _)

/-- Executable assembly of supplied pair certificates. Diagonal raw routes
are harmless singletons: they are neither certified nor used as remote channels. -/
def certificatesConfig (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d) :
    MultiplexedTransmission.Config n f where
  edge := E
  paths s d i := if distinct : s = d then [s] else (certs s d distinct).config.paths i

theorem certificatesConfig_channel (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d)
    (s d : Fin n) (distinct : s ≠ d) :
    (certificatesConfig E certs).channel s d = (certs s d distinct).config := by
  simp only [MultiplexedTransmission.Config.channel, certificatesConfig, dite_eq_right distinct]
  have hs := (certs s d distinct).source_eq
  have hd := (certs s d distinct).destination_eq
  have he := (certs s d distinct).edge_eq
  generalize hc : (certs s d distinct).config = c at hs hd he ⊢
  cases c with
  | mk source destination edge paths =>
    cases hs
    cases hd
    cases he
    rfl

theorem certificatesConfig_valid (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d) :
    MultiplexedTransmission.Valid (certificatesConfig E certs) := by
  intro s d distinct
  rw [certificatesConfig_channel E certs s d distinct]
  exact (certs s d distinct).valid

theorem certificatesConfig_disjoint (E : Adjacency n)
    (certs : ∀ s d, s ≠ d → VertexConnectivity.Certificate E f s d) :
    MultiplexedTransmission.InternallyDisjoint (certificatesConfig E certs) := by
  intro s d distinct
  rw [certificatesConfig_channel E certs s d distinct]
  exact (certs s d distinct).disjoint

/-- Graph existence layer only: Menger chooses each distinct-pair certificate.
The executable definitions above require no noncomputable choice of route data. -/
noncomputable def graphConfig (E : Adjacency n) (symmetric : Symmetric E)
    (f : Nat) (robust : RobustConnectivity E (2 * f)) :
    MultiplexedTransmission.Config n f :=
  certificatesConfig E (fun s d distinct =>
    VertexConnectivity.certificate E symmetric f robust s d distinct)

theorem graphConfig_edge (E : Adjacency n) (symmetric : Symmetric E)
    (robust : RobustConnectivity E (2 * f)) : (graphConfig E symmetric f robust).edge = E := rfl

theorem graphConfig_diagonal (E : Adjacency n) (symmetric : Symmetric E)
    (robust : RobustConnectivity E (2 * f)) (s : Fin n) (i : PathTransmission.Route f) :
    (graphConfig E symmetric f robust).paths s s i = [s] := by
  simp [graphConfig, certificatesConfig]

theorem graphConfig_valid (E : Adjacency n) (symmetric : Symmetric E)
    (robust : RobustConnectivity E (2 * f)) :
    MultiplexedTransmission.Valid (graphConfig E symmetric f robust) :=
  certificatesConfig_valid E _

theorem graphConfig_disjoint (E : Adjacency n) (symmetric : Symmetric E)
    (robust : RobustConnectivity E (2 * f)) :
    MultiplexedTransmission.InternallyDisjoint (graphConfig E symmetric f robust) :=
  certificatesConfig_disjoint E _

/-- A noncomputably selected protocol witness, not an executable route finder.
Given its explicit routes, the underlying compiledEIG algorithm is executable. -/
noncomputable def graphEIG (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (f : Nat) (robust : RobustConnectivity E (2 * f)) :
    Protocol n (PhysicalState n f) (PhysicalMessage n) :=
  compiledEIG d (graphConfig E symmetric f robust)

theorem graphEIG_solvesOn (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (hn : 2 ≤ n) (size : 3 * f < n) (robust : RobustConnectivity E (2 * f)) :
    SolvesOn E (graphEIG d E symmetric f robust) f :=
  compiledEIG_solvesOn d (graphConfig E symmetric f robust)
    (graphConfig_valid E symmetric robust) (graphConfig_disjoint E symmetric robust) hn size

theorem graphEIG_deadline (d : Bool) (E : Adjacency n) (symmetric : Symmetric E)
    (hn : 2 ≤ n) (robust : RobustConnectivity E (2 * f))
    (r : Run n (PhysicalMessage n)) (budget : faultCount r ≤ f) :
    NetworkSimulation.DecidesBy (masked E (graphEIG d E symmetric f robust)) r
      ((f + 1) * (n - 1)) :=
  compiledEIG_deadline d (graphConfig E symmetric f robust)
    (graphConfig_valid E symmetric robust) (graphConfig_disjoint E symmetric robust) hn r budget

/-- Exact Type-level existential characterization for n≥2 and symmetric
Boolean adjacency. Necessity has no equality premise on either witness type.
Sufficiency uses our finite Boolean packet's DecidableEq instance. This theorem
ranges over Type 0, and makes no n=0/1 claim (see singleton_solvesOn and
singleton_not_robust). It closes only this graph-solvability theorem slice. -/
theorem exists_protocol_iff (E : Adjacency n) (symmetric : Symmetric E) (hn : 2 ≤ n) :
    (Exists (fun S : Type => Exists (fun M : Type =>
      Exists (fun P : ByzantineLower.Protocol n S M => ByzantineConnectivity.SolvesOn E P f))))
      ↔ 3 * f < n ∧ ByzantineConnectivity.RobustConnectivity E (2 * f) := by
  constructor
  · rintro ⟨S, M, P, solves⟩
    exact necessary_conditions E P symmetric hn solves
  · rintro ⟨size, robust⟩
    exact ⟨PhysicalState n f, PhysicalMessage n, graphEIG false E symmetric f robust,
      graphEIG_solvesOn false E symmetric hn size robust⟩

end DistributedAlgorithms.NetworkConsensus
