import DistributedAlgorithms.ByzantineConnectivity

open DistributedAlgorithms.ByzantineLower
open DistributedAlgorithms.ByzantineConnectivity
open DistributedAlgorithms.Synchronous (Walk)

/- The canonical four identities are A,B,C,D. Only the A--B edge is
missing: in particular C--D remains present in both copies. -/
private def labels4 (p : Fin 4) : Role :=
  match p.val with
  | 0 => .A | 1 => .B | 2 => .C | _ => .D

private def edges4 (p q : Fin 4) : Bool :=
  !((p == 0 && q == 1) || (p == 1 && q == 0))

private theorem symmetric4 : Symmetric edges4 := by unfold Symmetric; decide

private theorem partition4 : Partition edges4 labels4 1 := by
  constructor
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · decide
  · decide
  · decide

example : edges4 0 1 = false ∧ edges4 1 0 = false ∧
    edges4 2 3 = true ∧ edges4 3 2 = true := by decide
example : ∀ p q : Fin 4, edges4 p q = false ↔ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  decide
example {S : Type u} {M : Type v} (P : Protocol 4 S M) : ¬ SolvesOn edges4 P 1 :=
  partition_obstruction edges4 P symmetric4 labels4 partition4
example : (List.finRange 4).map (projectionGood labels4 .zero) = [true, true, true, false] ∧
    (List.finRange 4).map (projectionGood labels4 .one) = [true, true, true, false] ∧
    (List.finRange 4).map (projectionGood labels4 .seam) = [true, true, false, true] := by decide
example : (List.finRange 4).map (projectionCopy labels4 .seam) = [true, false, false, false] := by
  decide

private def cloneBit (c : Fin 8) : Bool := decide (4 ≤ c.val)
private def cloneName (c : Fin 8) : Fin 4 := ⟨c.val % 4, Nat.mod_lt _ (by decide)⟩
private def clone (bit : Bool) (p : Fin 4) : Fin 8 :=
  ⟨p.val + if bit then 4 else 0, by cases bit <;> simp <;> omega⟩

/-- An explicit independent port table, indexed A0,B0,C0,D0,A1,B1,C1,D1.
It includes the two C--D chords and local self slots. -/
private def tableRoute (c : Fin 8) (p : Fin 4) : Option (Fin 8) :=
  let rows : List (List (Option (Fin 8))) :=
    [[some 0, none,   some 2, some 7],
     [none,   some 1, some 2, some 3],
     [some 0, some 1, some 2, some 3],
     [some 4, some 1, some 2, some 3],
     [some 4, none,   some 6, some 3],
     [none,   some 5, some 6, some 7],
     [some 4, some 5, some 6, some 7],
     [some 0, some 5, some 6, some 7]]
  (rows.getD c.val []).getD p.val none

example : ∀ c : Fin 8, ∀ p : Fin 4,
    (if p = cloneName c ∨ edges4 p (cloneName c) = true then
      some (clone (sourceCopy labels4 (cloneBit c) (cloneName c) p) p) else none) =
    tableRoute c p := by decide

example : ∀ c : Fin 8, tableRoute c (cloneName c) = some c := by decide
example : tableRoute 0 3 = some 7 ∧ tableRoute 7 0 = some 0 ∧
    tableRoute 4 3 = some 3 ∧ tableRoute 3 0 = some 4 ∧
    tableRoute 2 3 = some 3 ∧ tableRoute 3 2 = some 2 ∧
    tableRoute 6 3 = some 7 ∧ tableRoute 7 2 = some 6 := by decide

/- The test protocol uses every original identity, receiver, clock and old
state. It has omissions, asymmetric sends, a stored full inbox and unequal
decision times. It is deliberately not a consensus solution. -/
private structure FixtureState where
  bit : Bool
  code : Nat
  seen : List (Option Nat)
  deriving DecidableEq, Repr

private def fixture (n : Nat) : Protocol n FixtureState Nat where
  init p bit := ⟨bit, 10 * p.val + if bit then 7 else 2, []⟩
  send p q t s :=
    if (p.val + 2 * q.val + t) % 4 = 0 then none
    else some (100 * p.val + 10 * q.val + 3 * t + s.code)
  next p t s received :=
    ⟨s.bit, s.code + 100 * p.val + 10 * t +
      ((List.finRange n).map (fun q => (q.val + 1) * (received q).getD (q.val + 1))).sum,
      (List.finRange n).map received⟩
  decide p t s := if p.val + 2 ≤ t then some s.bit else none

/-- This evaluator uses the literal table and the original methods. It never
calls referenceState, sourceCopy, masked, or projectionRun. -/
private def tableState : Nat → Fin 8 → FixtureState
  | 0, c => (fixture 4).init (cloneName c) (cloneBit c)
  | t + 1, c => (fixture 4).next (cloneName c) t (tableState t c)
      (fun p => (tableRoute c p).bind (fun sender =>
        (fixture 4).send p (cloneName c) t (tableState t sender)))

private def normal (view : Projection) : Run 4 Nat := projectionRun edges4 (fixture 4) labels4 view

example : ∀ t : Fin 4, ∀ c : Fin 8,
    referenceState edges4 (fixture 4) labels4 t.val (cloneBit c) (cloneName c) =
      tableState t.val c := by decide

-- Direct evaluation, independent of projection_state/local_simulation.
example : ∀ t : Fin 4, ∀ p : Fin 4, (normal .zero).good p = true →
    state (masked edges4 (fixture 4)) (normal .zero) t.val p =
      tableState t.val (clone false p) := by decide
example : ∀ t : Fin 4, ∀ p : Fin 4, (normal .one).good p = true →
    state (masked edges4 (fixture 4)) (normal .one) t.val p =
      tableState t.val (clone true p) := by decide
example : ∀ t : Fin 4, ∀ p : Fin 4, (normal .seam).good p = true →
    state (masked edges4 (fixture 4)) (normal .seam) t.val p =
      tableState t.val (if p = 0 then 4 else clone false p) := by decide

example : faultCount (normal .zero) = 1 ∧ faultCount (normal .one) = 1 ∧
    faultCount (normal .seam) = 1 := by decide

-- Receiver-dependent replay, old sender state, asymmetric sends, omissions.
example : (normal .zero).faultyWire 0 3 0 = some 337 ∧
    (normal .zero).faultyWire 0 3 1 = some 342 ∧
    (normal .one).faultyWire 0 3 0 = some 332 ∧
    (normal .one).faultyWire 0 3 1 = some 347 := by decide
example : (normal .seam).faultyWire 0 2 0 = some 227 ∧
    (normal .seam).faultyWire 0 2 1 = none ∧
    (normal .seam).faultyWire 0 2 3 = none := by decide

-- Both local self omission and a concrete local self message survive masking.
example : (state (masked edges4 (fixture 4)) (normal .seam) 1 0).seen.getD 0 none = none ∧
    (state (masked edges4 (fixture 4)) (normal .seam) 1 3).seen.getD 3 none = some 362 := by
  decide

-- The zero witness B0 and one witness A1 decide at different boundaries;
-- those very decisions appear in the actual seam at their own times.
example : observe (masked edges4 (fixture 4)) (normal .zero) 2 1 = none ∧
    observe (masked edges4 (fixture 4)) (normal .zero) 3 1 = some false ∧
    observe (masked edges4 (fixture 4)) (normal .one) 1 0 = none ∧
    observe (masked edges4 (fixture 4)) (normal .one) 2 0 = some true := by decide
example : observe (masked edges4 (fixture 4)) (normal .seam) 3 1 = some false ∧
    observe (masked edges4 (fixture 4)) (normal .seam) 2 0 = some true := by decide

/- A separate ordinary run has B faulty, so its nonedge to A actually carries
an arbitrary inhabited external transcript. Self loops are also absent. -/
private def loopless4 (p q : Fin 4) : Bool := p != q && edges4 p q

private def hostile : Run 4 Nat where
  input p := p == 2
  good p := p != 1
  faultyWire t p q := some (9000 + 100 * p.val + 10 * q.val + t)

private def silentNonedge : Run 4 Nat :=
  { hostile with faultyWire := fun t p q => if edges4 p q then hostile.faultyWire t p q else none }

example : loopless4 0 0 = false ∧ loopless4 3 3 = false ∧
    loopless4 0 1 = false ∧ loopless4 1 0 = false := by decide
example : hostile.faultyWire 0 1 0 = some 9100 ∧
    inbox (masked loopless4 (fixture 4)) hostile 0
      (state (masked loopless4 (fixture 4)) hostile 0) 0 1 = some 9100 ∧
    maskInbox loopless4 0
      (inbox (masked loopless4 (fixture 4)) hostile 0
        (state (masked loopless4 (fixture 4)) hostile 0) 0) 1 = none ∧
    (state (masked loopless4 (fixture 4)) hostile 1 0).seen.getD 1 none = none := by decide

example (t : Nat) (p : Fin 4) :
    state (masked loopless4 (fixture 4)) hostile t p =
      state (masked loopless4 (fixture 4)) silentNonedge t p := by
  apply masked_nonedge_invariant loopless4 (fixture 4) hostile silentNonedge rfl rfl ?_ t p
  intro t p q edge
  simp only [loopless4, Bool.and_eq_true] at edge
  have present : edges4 p q = true := edge.2
  simp [silentNonedge, present]

-- Self ignores even a hostile external self transcript on a missing loop;
-- this includes the faulty identity's ghost, as required by the base model.
example : hostile.faultyWire 0 3 3 = some 9330 ∧
    (masked loopless4 (fixture 4)).send 3 3 0 ((fixture 4).init 3 false) = some 362 ∧
    (state (masked loopless4 (fixture 4)) hostile 1 3).seen.getD 3 none = some 362 ∧
    (state (masked loopless4 (fixture 4)) hostile 1 1).seen.getD 1 none = some 122 := by decide

example : (masked loopless4 (fixture 4)).send 0 1 0 ((fixture 4).init 0 false) = none ∧
    (fixture 4).send 0 1 0 ((fixture 4).init 0 false) = some 12 ∧
    (state (masked loopless4 (fixture 4)) hostile 1 2).seen.getD 1 none = some 9120 := by decide

-- Missing faulty ports are ignored for arbitrary types, rounds and payloads,
-- not only the finite fixture's particular hostile transcript.
example {S : Type u} {M : Type v} {n : Nat} (E : Adjacency n) (P : Protocol n S M)
    (r : Run n M) (t : Nat) (s : Fin n → S) (q p : Fin n)
    (hne : p ≠ q) (he : E p q = false) :
    maskInbox E q (inbox (masked E P) r t s q) p = none := by
  rw [masked_inbox]
  exact networkInbox_nonedge E P r t s q p hne he

/- Nonsingleton groups: A={0,1}, B={2,3}, C={4,5}, D={6,7}.
All edges other than A--B remain, including within each group and C--D. -/
private def labels8 (p : Fin 8) : Role :=
  if p.val < 2 then .A else if p.val < 4 then .B else if p.val < 6 then .C else .D

private def edges8 (p q : Fin 8) : Bool :=
  !decide ((labels8 p = .A ∧ labels8 q = .B) ∨ (labels8 p = .B ∧ labels8 q = .A))

private theorem partition8 : Partition edges8 labels8 2 := by
  constructor
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · decide
  · decide
  · decide

example : Symmetric edges8 := by unfold Symmetric; decide
example : [roleCount labels8 .A, roleCount labels8 .B, roleCount labels8 .C, roleCount labels8 .D] =
    [2, 2, 2, 2] := by decide
example : ∀ t : Fin 3, ∀ p : Fin 8, projectionGood labels8 .seam p = true →
    state (masked edges8 (fixture 8)) (projectionRun edges8 (fixture 8) labels8 .seam) t.val p =
      referenceState edges8 (fixture 8) labels8 t.val (projectionCopy labels8 .seam p) p := by decide

example {S : Type u} {M : Type v} (P : Protocol 8 S M) : ¬ SolvesOn edges8 P 2 :=
  partition_obstruction edges8 P (by unfold Symmetric; decide) labels8 partition8

/- Empty fault groups and zero-fault disconnection use the same theorem. -/
private def emptyC (p : Fin 3) : Role := if p = 0 then .A else if p = 1 then .B else .D
private def emptyD (p : Fin 3) : Role := if p = 0 then .A else if p = 1 then .B else .C
private def disconnected3 (p q : Fin 3) : Bool :=
  !((p == 0 && q == 1) || (p == 1 && q == 0))

private theorem partitionEmptyC : Partition disconnected3 emptyC 1 := by
  constructor
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · decide
  · decide
  · decide

private theorem partitionEmptyD : Partition disconnected3 emptyD 1 := by
  constructor
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · decide
  · decide
  · decide

example : roleCount emptyC .C = 0 ∧ roleCount emptyD .D = 0 := by decide
example : faultCount (projectionRun disconnected3 (fixture 3) emptyC .seam) = 0 ∧
    faultCount (projectionRun disconnected3 (fixture 3) emptyD .zero) = 0 ∧
    faultCount (projectionRun disconnected3 (fixture 3) emptyD .one) = 0 := by decide
example : ∀ t : Fin 3, ∀ p : Fin 3,
    state (masked disconnected3 (fixture 3)) (projectionRun disconnected3 (fixture 3) emptyC .seam)
      t.val p = referenceState disconnected3 (fixture 3) emptyC t.val
        (projectionCopy emptyC .seam p) p := by decide
example : ∀ t : Fin 3, ∀ p : Fin 3,
    state (masked disconnected3 (fixture 3)) (projectionRun disconnected3 (fixture 3) emptyD .zero)
      t.val p = referenceState disconnected3 (fixture 3) emptyD t.val false p := by decide

example {S : Type u} {M : Type v} (P : Protocol 3 S M) : ¬ SolvesOn disconnected3 P 1 :=
  partition_obstruction disconnected3 P (by unfold Symmetric; decide) emptyC partitionEmptyC
example {S : Type u} {M : Type v} (P : Protocol 3 S M) : ¬ SolvesOn disconnected3 P 1 :=
  partition_obstruction disconnected3 P (by unfold Symmetric; decide) emptyD partitionEmptyD

private def labels2 (p : Fin 2) : Role := if p = 0 then .A else .B
private def edgeless (n : Nat) : Adjacency n := fun _ _ => false

private theorem partition2 : Partition (edgeless 2) labels2 0 := by
  constructor
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · decide
  · decide
  · decide

example {S : Type u} {M : Type v} (P : Protocol 2 S M) : ¬ SolvesOn (edgeless 2) P 0 :=
  partition_obstruction _ P (by unfold Symmetric; decide) labels2 partition2
example : ∀ t : Fin 4, ∀ p : Fin 2,
    state (masked (edgeless 2) (fixture 2)) (projectionRun (edgeless 2) (fixture 2) labels2 .seam)
      t.val p = referenceState (edgeless 2) (fixture 2) labels2 t.val
        (projectionCopy labels2 .seam p) p := by decide

/- The finite cut split includes full, partial, empty, zero-budget and slack
cases. Lists are the actual filtered finRange, take f, and drop f. -/
private def cut9 (p : Fin 9) : Bool := p == 1 || p == 3 || p == 4 || p == 6 || p == 8

example : cutMembers cut9 = [1, 3, 4, 6, 8] ∧ cutSize cut9 = 5 ∧
    cutC cut9 3 = [1, 3, 4] ∧ cutD cut9 3 = [6, 8] := by decide
example : cutC cut9 4 = [1, 3, 4, 6] ∧ cutD cut9 4 = [8] ∧
    cutC cut9 7 = [1, 3, 4, 6, 8] ∧ cutD cut9 7 = [] := by decide
example : (cutC cut9 3).length ≤ 3 ∧ (cutD cut9 3).length ≤ 3 :=
  ⟨cutC_bound _ _, cutD_bound _ (by decide)⟩
example : (cutC cut9 7).length ≤ 7 ∧ (cutD cut9 7).length ≤ 7 :=
  ⟨cutC_bound _ _, cutD_bound _ (by decide)⟩
example : cutC (fun _ : Fin 9 => false) 0 = [] ∧
    cutD (fun _ : Fin 9 => false) 0 = [] := by decide
example : (cutD (fun _ : Fin 9 => false) 0).length ≤ 0 := cutD_bound _ (by decide)
example : (cutC (fun _ : Fin 9 => true) 5).length = 5 ∧
    (cutD (fun _ : Fin 9 => true) 5).length = 4 := by decide
example (p : Fin 9) (hc : p ∈ cutC cut9 3) (hd : p ∈ cutD cut9 3) : False :=
  cut_split_disjoint cut9 3 p hc hd

/- Finite seed/wait/hop witnesses in the actual cut-filtered graph, and an
unreachable endpoint proved for every finite time, not a bounded search. -/
private def path4 (p q : Fin 4) : Bool := decide (p.val + 1 = q.val ∨ q.val + 1 = p.val)
private def noCut : Fin 4 → Bool := fun _ => false
private def middleCut (p : Fin 4) : Bool := p == 1

example : Symmetric path4 := by unfold Symmetric; decide
example : Walk (cutEdges path4 noCut) (fun p => p == 0) 0 0 := Walk.seed 0 (by decide)
example : Walk (cutEdges path4 noCut) (fun p => p == 0) 1 0 :=
  Walk.wait (Walk.seed 0 (by decide))
example : Walk (cutEdges path4 noCut) (fun p => p == 0) 3 3 :=
  Walk.hop (Walk.hop (v := 2) (Walk.hop (v := 1) (Walk.seed 0 (by decide)) (by decide))
    (by decide)) (by decide)
example : Reachable path4 noCut 0 3 :=
  ⟨3, Walk.hop (Walk.hop (v := 2) (Walk.hop (v := 1) (Walk.seed 0 (by decide)) (by decide))
    (by decide)) (by decide)⟩

private theorem isolated_walk {t : Nat} {p : Fin 4}
    (walk : Walk (cutEdges path4 middleCut) (fun q => q == 0) t p) : p = 0 := by
  induction walk with
  | seed p hp => simpa using hp
  | wait _ ih => exact ih
  | @hop t u v _ edge ih =>
      subst u
      have absent : ∀ q : Fin 4, cutEdges path4 middleCut 0 q = false := by decide
      rw [absent] at edge
      contradiction

private theorem separated_path : ¬ Reachable path4 middleCut 0 3 := by
  rintro ⟨t, walk⟩
  have impossible := isolated_walk walk
  contradiction

example : Partition path4 (cutLabel path4 middleCut 1 0) 1 :=
  cut_partition _ _ (by decide) 0 3 (by decide) (by decide) separated_path
example : cutLabel path4 middleCut 1 0 0 = .A :=
  (cutLabel_A _ _ _ _ _).mpr ⟨rfl, reachable_self _ _ _⟩
example : cutLabel path4 middleCut 1 0 3 = .B :=
  (cutLabel_B _ _ _ _ _).mpr ⟨rfl, separated_path⟩
example : cutLabel path4 middleCut 1 0 1 = .C := (cutLabel_C _ _ _ _ _).mpr (by decide)
example : roleCount (cutLabel path4 middleCut 1 0) .D = 0 := by
  have bound := roleCount_le_list (cutLabel path4 middleCut 1 0) .D (cutD middleCut 1)
    (fun p hp => (cutLabel_D _ _ _ _ _).mp hp)
  have empty : (cutD middleCut 1).length = 0 := by decide
  omega

example {S : Type u} {M : Type v} (P : Protocol 4 S M) : ¬ SolvesOn path4 P 1 :=
  cut_obstruction _ P (by unfold Symmetric; decide) middleCut (by decide)
    0 3 (by decide) (by decide) separated_path

-- Unrestricted API checks, including the exact population gate and arbitrary
-- finite witness lengths in the named criterion.
example {S : Type u} {M : Type v} {n f : Nat} (E : Adjacency n) (P : Protocol n S M)
    (sym : Symmetric E) (hn : 2 ≤ n) (h : SolvesOn E P f) :
    3 * f < n ∧ RobustConnectivity E (2 * f) := necessary_conditions E P sym hn h

example {S : Type u} {M : Type v} {n f : Nat} (E : Adjacency n) (P : Protocol n S M)
    (sym : Symmetric E) (hn : 2 ≤ n) (h : SolvesOn E P f)
    (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f)
    (a b : Fin n) (ha : cut a = false) (hb : cut b = false) :
    ∃ t, Walk (cutEdges E cut) (fun p => p == a) t b :=
  (connectivity_necessity E P sym hn h).2 cut budget a b ha hb

example (f : Nat) : SolvesOn (edgeless 1) singletonProtocol f := singleton_solvesOn _ f
example (f : Nat) : ¬ RobustConnectivity (edgeless 1) (2 * f) := singleton_not_robust _ _

#print axioms masked_inbox
#print axioms masked_state_succ
#print axioms masked_nonedge_invariant
#print axioms reference_state_succ
#print axioms local_simulation
#print axioms projection_state
#print axioms partition_obstruction
#print axioms cut_split_disjoint
#print axioms cutD_bound
#print axioms walk_outside
#print axioms reachable_step
#print axioms cut_partition
#print axioms cut_obstruction
#print axioms population_necessity_on
#print axioms connectivity_necessity
#print axioms necessary_conditions
#print axioms singleton_solvesOn
