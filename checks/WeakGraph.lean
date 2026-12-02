import Lean
import DistributedAlgorithms.WeakGraph

open DistributedAlgorithms
open ByzantineLower (Protocol Run state inbox observe faultCount)
open ByzantineConnectivity (Adjacency Symmetric Role Partition masked maskInbox cutSize cutEdges
  Reachable reachable_self reachable_step RobustConnectivity)
open WeakByzantine (WeakSolves WeakCorrect)
open WeakGraph

section Signatures
variable {n f : Nat} {S : Type u} {M : Type v} (E : Adjacency n) (P : Protocol n S M)
    (sym : Symmetric E) (label : Fin n → Role) (part : Partition E label f)

example : ¬ WeakSolves (masked E P) f := WeakGraph.weak_partition_obstruction E P sym label part

example (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f) (a b : Fin n)
    (ha : cut a = false) (hb : cut b = false) (apart : ¬ Reachable E cut a b) :
    ¬ WeakSolves (masked E P) f := WeakGraph.weak_cut_obstruction E P sym cut budget a b ha hb apart

example (hn : 3 ≤ n) (h : WeakSolves (masked E P) f) : 3 * f < n ∧ RobustConnectivity E (2*f) :=
  WeakGraph.weak_connectivity_necessity E P sym hn h

example (hn : 3 ≤ n) : (∃ (S M : Type) (P : Protocol n S M), WeakSolves (masked E P) f) ↔
    3 * f < n ∧ RobustConnectivity E (2*f) := WeakGraph.weak_graph_iff E sym hn

example (x y : Int → Bool) (t : Nat) (i : Int) (p : Fin n)
    (h : ∀ j, i - t ≤ j → j ≤ i + t → x j = y j) :
    coverState E P label x t i p = coverState E P label y t i p := cover_locality E P label x y t i p h

example (input : Int → Bool) (view : Projection) (i : Int) (q : Fin n) (t : Nat)
    (good : (projectedRun E P label input view i).good q = true) :
    observe (masked E P) (projectedRun E P label input view i) t q =
      coverObserve E P label input t (projectedSheet label view i q) q :=
  projected_observe E P label input sym part view i t q (of_decide_eq_true good)

-- Each comparison allows the two observations to occur at different boundaries.
example (input : Int → Bool) (h : WeakSolves (masked E P) f) (i : Int) (a b : Fin n)
    (ha : label a = .A) (hb : label b = .B) {t u : Nat} {v w : Bool}
    (first : coverObserve E P label input t i a = some v)
    (second : coverObserve E P label input u i b = some w) : v = w :=
  projected_agreement E P label input sym part .straight i
    (h _ (projected_budget E P label input part .straight i))
    (by simp [Projection.badRole, ha]) (by simp [Projection.badRole, hb]) first second

example (input : Int → Bool) (h : WeakSolves (masked E P) f) (i : Int) (a b : Fin n)
    (ha : label a = .A) (hb : label b = .B) {t u : Nat} {v w : Bool}
    (first : coverObserve E P label input t i b = some v)
    (second : coverObserve E P label input u (i+1) a = some w) : v = w := by
  apply projected_agreement E P label input sym part .seam i
    (h _ (projected_budget E P label input part .seam i)) (p := b) (q := a)
    (by simp [Projection.badRole, hb]) (by simp [Projection.badRole, ha])
  · simpa [projectedSheet, hb] using first
  · simpa [projectedSheet, ha] using second

end Signatures

namespace WeakGraphChecks

private def complete (n : Nat) : Adjacency n := fun p q => decide (p ≠ q)

private theorem complete_sym (n : Nat) : Symmetric (complete n) := by
  intro p q
  simp [complete, ne_comm]

private theorem complete_mask {n : Nat} {S : Type u} {M : Type v} (P : Protocol n S M) :
    masked (complete n) P = P := by
  have allowed (p q : Fin n) : p = q ∨ complete n p q = true := by
    by_cases h : p = q <;> simp [complete, h]
  have pass (q : Fin n) (ports : Fin n → Option M) : maskInbox (complete n) q ports = ports := by
    funext p
    simp [maskInbox, allowed]
  cases P
  simp [masked, allowed, pass]

-- With two identities even a missing diagonal is local, and all peer ports pass.
example : WeakSolves (masked (complete 2) WeakByzantine.twoProtocol) 1 ∧
    ¬ (3 * 1 < 2) ∧ ¬ RobustConnectivity (complete 2) (2 * 1) := by
  rw [complete_mask]
  exact ⟨WeakByzantine.two_solves 1, by decide, fun robust => (by decide : ¬ (2*1+2 ≤ 2)) robust.1⟩

private theorem complete_robust {k n : Nat} (room : k+2 ≤ n) : RobustConnectivity (complete n) k := by
  refine ⟨room, ?_⟩
  intro cut _ a b ha hb
  by_cases eq : a = b
  · subst b; exact reachable_self _ _ _
  · exact reachable_step _ _ _ ha (reachable_self _ _ _) hb (decide_eq_true eq)

example : ∃ (S M : Type) (P : Protocol 4 S M), WeakSolves (masked (complete 4) P) 1 :=
  (WeakGraph.weak_graph_iff _ (complete_sym 4) (by decide)).2 ⟨by decide, complete_robust (by decide)⟩

-- The graph clause alone holds on K₆ at f=2.
example {S : Type u} {M : Type v} (P : Protocol 6 S M) :
    RobustConnectivity (complete 6) 4 ∧ ¬ WeakSolves (masked (complete 6) P) 2 := by
  refine ⟨complete_robust (by decide), fun h => ?_⟩
  have size := (WeakGraph.weak_connectivity_necessity _ P (complete_sym 6) (by decide) h).1
  omega

-- Vertex 0 is isolated. With f=0 the empty cut already separates it from 2.
private def disconnected (p q : Fin 3) : Bool := p != q && p != 0 && q != 0

private theorem isolated {n : Nat} (E : Adjacency n) (cut : Fin n → Bool) (a b : Fin n)
    (distinct : a ≠ b) (noHop : ∀ p, cutEdges E cut a p = false) : ¬ Reachable E cut a b := by
  rintro ⟨t, walk⟩
  suffices b = a from distinct this.symm
  clear distinct
  induction walk with
  | seed _ h => simpa using h
  | wait _ ih => exact ih
  | hop _ edge ih => rw [ih, noHop] at edge; contradiction

example {S : Type u} {M : Type v} (P : Protocol 3 S M) :
    3 * 0 < 3 ∧ ¬ WeakSolves (masked disconnected P) 0 :=
  ⟨by decide, WeakGraph.weak_cut_obstruction _ P (by unfold ByzantineConnectivity.Symmetric; decide) (fun _ => false)
    (by decide) 0 2 rfl rfl (isolated _ _ _ _ (by decide) (by decide))⟩

/- The oracle indexes numeric groups 0,1,2,3. Each row is one receiver's
four incoming group offsets. There is an extra missing B–D edge so that a
bad D can send an inhabited packet into a disabled port at B. -/
private def roleOf (g : Fin 4) : Role := ([.A, .B, .C, .D] : List Role).getD g.val .D

private def graph {n : Nat} (group : Fin n → Fin 4) (p q : Fin n) : Bool :=
  let a := group p
  let b := group q
  p != q && !((a == 1 && (b == 0 || b == 3)) || (b == 1 && (a == 0 || a == 3)))

private def portRow (receiver sender : Fin 4) : Option Int :=
  let rows : List (List (Option Int)) := [
    [some 0,    none,   some 0, some (-1)],
    [none,      some 0, some 0, none],
    [some 0,    some 0, some 0, some 0],
    [some 1,    none,   some 0, some 0]]
  (rows[receiver.val]!)[sender.val]!

-- Messages distinguish sender, receiver, time, old state, and a genuine
-- omission. Each observer decides only once, at its own boundary.
private def probe (n : Nat) : Protocol n (Bool × Nat) Nat where
  init p bit := (bit, 2 * p.val + bit.toNat)
  send p q t s := if (p.val + 2 * q.val + t) % 7 = 4 then none
    else some (1000 * p.val + 100 * q.val + 10 * t + s.2)
  next p t s ports :=
    let total := ((List.finRange n).map fun q => (q.val + 1) * ((ports q).map Nat.succ).getD 0).sum
    (s.1, (s.2 + p.val + t + total) % 37)
  decide p t s := if t = p.val + 1 then some s.1 else none

private def tableState {n : Nat} (group : Fin n → Fin 4) : Nat → Int → Fin n → Bool × Nat
  | 0, i, p => (probe n).init p (if i < 0 then false else true)
  | t+1, i, q => (probe n).next q t (tableState group t i q) fun p =>
      (portRow (group q) (group p)).bind fun d =>
        (probe n).send p q t (tableState group t (i + d) p)

/-- Compare complete states and observations against the literal port table.
Check every nominal input, flag and unmasked transcript entry, even at a
faulty receiver or on a disabled peer port. -/
private def compareAt {n : Nat} (group : Fin n → Fin 4) (view : Projection) (t : Nat) (i : Int) : Bool :=
  let E := graph group
  let P := probe n
  let label := roleOf ∘ group
  let r := projectedRun E P label stepInput view i
  let sheet q := if view == .seam && group q == 0 then i + 1 else i
  let bad : Fin 4 := if view == .seam then 2 else 3
  (List.finRange n).all fun q =>
    let j := sheet q
    let expected := tableState group t j q
    coverState E P label stepInput t i q == tableState group t i q &&
    coverObserve E P label stepInput t j q == P.decide q t expected &&
    r.input q == decide (0 ≤ j) && r.good q == (group q != bad) &&
    (group q == bad || (state (masked E P) r t q == expected &&
      observe (masked E P) r t q == P.decide q t expected)) &&
    (List.finRange n).all fun p =>
      let offset := (portRow (group q) (group p)).getD 0
      r.faultyWire t p q == P.send p q t (tableState group t (j + offset) p)

private def compareViews {n : Nat} (group : Fin n → Fin 4) : Bool :=
  [.straight, .seam].all fun view =>
    [0, 1, 2].all fun t =>
      ([-3, -1, 0, 3] : List Int).all fun i => compareAt group view t i

private def groups8 (p : Fin 8) : Fin 4 := ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩
private def emptyC (p : Fin 3) : Fin 4 := [0, 1, 3][p.val]!
private def emptyD (p : Fin 3) : Fin 4 := [0, 1, 2][p.val]!
private def emptyBoth (p : Fin 3) : Fin 4 := [0, 1, 1][p.val]!

#guard compareViews (id : Fin 4 → Fin 4)
#guard compareViews groups8
#guard compareViews emptyC
#guard compareViews emptyD
#guard compareViews emptyBoth

private abbrev E4 := graph (id : Fin 4 → Fin 4)
private abbrev run4 := projectedRun E4 (probe 4) roleOf stepInput
private abbrev realPort (view : Projection) (i : Int) (t : Nat) (q p : Fin 4) :=
  let r := run4 view i
  maskInbox E4 q (inbox (masked E4 (probe 4)) r t (state (masked E4 (probe 4)) r t) q) p

-- At the seam between -1 and 0, A₀ and D₋₁ read one another. C–D
-- stays in its sheet in both directions. A self send survives a missing loop.
example : realPort .seam (-1) 0 0 3 = some 3006 ∧ realPort .seam (-1) 0 3 0 = some 301 ∧
    realPort .straight 0 0 2 3 = some 3207 ∧ realPort .seam (-1) 0 3 2 = some 2304 ∧
    E4 0 0 = false ∧ realPort .seam (-1) 0 0 0 = some 1 := by decide

-- An actual faulty nonedge packet and an actual omitted peer packet.
example : (run4 .straight 0).good 3 = false ∧ (run4 .straight 0).good 1 = true ∧ E4 3 1 = false ∧
    (run4 .straight 0).faultyWire 0 3 1 = some 3107 ∧ realPort .straight 0 0 1 3 = none ∧
    E4 0 2 = true ∧ realPort .straight 0 0 2 0 = none := by decide

-- All four inputs are assigned, including bad D or bad C, respectively.
example : (List.finRange 4).map (run4 .straight (-1)).input = [false, false, false, false] ∧
    (List.finRange 4).map (run4 .seam (-1)).input = [true, false, false, false] ∧
    faultCount (run4 .straight (-1)) = 1 ∧ faultCount (run4 .seam (-1)) = 1 := by decide

example : ∀ v : Bool,
    (∀ p : Fin 4, (uniformRun (M := Nat) v).good p = true) ∧
    (∀ p : Fin 4, (uniformRun (M := Nat) v).input p = v) ∧
    (∀ p : Fin 4, observe (masked E4 (probe 4)) (uniformRun v) (p.val + 1) p = some v) := by decide

-- At radius two these intervals end at -1 and begin at 0 respectively.
-- At the step itself, D on the left and A on the right see a changed port.
example : ∀ p : Fin 4,
    coverState E4 (probe 4) roleOf stepInput 2 (-3) p =
      state (masked E4 (probe 4)) (uniformRun false) 2 p ∧
    coverState E4 (probe 4) roleOf stepInput 2 2 p =
      state (masked E4 (probe 4)) (uniformRun true) 2 p := by decide

example : coverState E4 (probe 4) roleOf stepInput 1 (-1) 3 ≠
      state (masked E4 (probe 4)) (uniformRun false) 1 3 ∧
    coverState E4 (probe 4) roleOf stepInput 1 0 0 ≠
      state (masked E4 (probe 4)) (uniformRun true) 1 0 := by decide

-- The two validity premises can fail separately in ordinary projections.
example : let r := projectedRun (graph emptyC) (probe 3) (roleOf ∘ emptyC) stepInput .seam (-1)
    (∀ p, r.good p = true) ∧ ¬ (∃ v, ∀ p, r.input p = v) := by decide

example : (∀ p, (run4 .straight (-1)).input p = false) ∧
    ¬ (∀ p, (run4 .straight (-1)).good p = true) := by decide

example : observe (masked E4 (probe 4)) (run4 .straight (-1)) 2 1 = some false ∧
    observe (masked E4 (probe 4)) (run4 .seam (-1)) 2 1 = some false ∧
    observe (masked E4 (probe 4)) (run4 .seam (-1)) 1 0 = some true ∧
    observe (masked E4 (probe 4)) (run4 .straight 0) 1 0 = some true ∧
    observe (masked E4 (probe 4)) (run4 .seam (-1)) 1 1 = none ∧
    observe (masked E4 (probe 4)) (run4 .seam (-1)) 2 0 = none := by decide

-- At n=4, f=1 the size test passes. Deleting both separator identities
-- blocks every hop out of A, so the graph test fails at exactly 2f deletions.
example {S : Type u} {M : Type v} (P : Protocol 4 S M) :
    3 * 1 < 4 ∧ ¬ RobustConnectivity E4 2 ∧ ¬ WeakSolves (masked E4 P) 1 := by
  let cut : Fin 4 → Bool := fun p => p == 2 || p == 3
  have apart : ¬ Reachable E4 cut 0 1 := isolated E4 cut 0 1 (by decide) (by decide)
  exact ⟨by decide, fun h => apart (h.2 cut (by decide) 0 1 rfl rfl),
    WeakGraph.weak_cut_obstruction _ P (by unfold ByzantineConnectivity.Symmetric; decide)
      cut (by decide) 0 1 rfl rfl apart⟩

end WeakGraphChecks

#print axioms sourceSheet_bounds
#print axioms cover_locality
#print axioms uniform_state_of_ball
#print axioms uniform_decision
#print axioms projected_faultCount
#print axioms projected_budget
#print axioms projected_sources
#print axioms projected_state
#print axioms projected_observe
#print axioms projected_agreement
#print axioms propagate_event
#print axioms weak_partition_obstruction
#print axioms weak_cut_obstruction
#print axioms weak_connectivity_necessity
#print axioms weak_graph_iff

open Lean in
private def bookDependencies (root : Name) (leaves : List Name := []) : Elab.Command.CommandElabM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut visited : NameSet := {}
  while let n :: tail := pending do
    pending := tail
    if visited.contains n then continue
    visited := visited.insert n
    if leaves.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    unless `DistributedAlgorithms |>.isPrefixOf env.header.moduleNames[idx]! do continue
    let some info := env.checked.get.find? n | throwError "Missing kernel declaration {n}"
    pending := info.getUsedConstantsAsSet.toList ++ pending
  return visited

-- Inspect kernel proof bodies as well as types. The positive EIG branch is
-- allowed strong sufficiency. The negative branch cannot even use strong Solves.
open Lean in
run_cmd do
  let whole ← bookDependencies ``weak_graph_iff
  let negative ← bookDependencies ``weak_connectivity_necessity
  for n in [``ByzantineLower.no_three_process_protocol, ``ByzantinePopulation.no_population_protocol,
      ``ByzantinePopulation.population_necessity, ``ByzantineConnectivity.partition_obstruction,
      ``ByzantineConnectivity.cut_obstruction, ``ByzantineConnectivity.connectivity_necessity,
      ``ByzantineConnectivity.necessary_conditions, ``NetworkConsensus.exists_protocol_iff] do
    if whole.contains n then throwError "Strong impossibility dependency {n}"
  for n in [``ByzantineLower.Correct, ``ByzantineLower.Solves, ``ByzantineConnectivity.SolvesOn] do
    if negative.contains n then throwError "Strong agreement in the negative branch: {n}"
  for n in [``WeakPopulation.weak_population_necessity, ``WeakThree.no_three_process_weak_protocol,
      ``weak_cut_obstruction, ``ByzantineConnectivity.cut_partition, ``weak_partition_obstruction,
      ``cover_locality, ``uniform_decision, ``projected_state, ``projected_observe, ``projected_budget,
      ``projected_agreement, ``propagate_event] do
    unless negative.contains n do throwError "Missing weak necessity dependency {n}"
  for n in [``weak_connectivity_necessity, ``WeakByzantine.graphEIG_weak_solves] do
    unless whole.contains n do throwError "Missing graph equivalence dependency {n}"

  -- Treat the verified uniform decision lemma as a leaf. Everything else
  -- in the graph obstruction must carry the events without invoking validity.
  let events ← bookDependencies ``weak_partition_obstruction [``uniform_decision]
  if events.contains ``WeakCorrect.validity then throwError "Validity used outside the uniform runs"
  for n in [``WeakCorrect.termination, ``WeakCorrect.agreement] do
    unless events.contains n do throwError "Missing event dependency {n}"
  let uniform ← bookDependencies ``uniform_decision
  for n in [``uniformRun, ``WeakCorrect.validity, ``WeakCorrect.termination] do
    unless uniform.contains n do throwError "Missing uniform execution dependency {n}"

  for ax in ← collectAxioms ``weak_graph_iff do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected entry in the transitive axioms {ax}"
