import DistributedAlgorithms.VertexConnectivity

open DistributedAlgorithms
open ByzantineConnectivity VertexConnectivity

-- These boundaries must not become vacuously connected when no pair exists.
example (E : Adjacency 0) (hs : Symmetric E) (k : Nat) :
    ¬ (graph E hs).IsVertexConnected (k + 1) := by
  rw [← robustConnectivity_iff_isVertexConnected]
  intro h
  have := h.1
  omega

example (E : Adjacency 1) (hs : Symmetric E) (k : Nat) :
    ¬ (graph E hs).IsVertexConnected (k + 1) := by
  rw [← robustConnectivity_iff_isVertexConnected]
  exact singleton_not_robust E k

-- Every Boolean mask, not only masks at the connectivity threshold.
example (cut : Fin 4 → Bool) : cutSize cut = (cutFinset cut).card :=
  cutSize_eq_card cut

-- The bridge must supply a fixed, valid, injective family on the original E.
example {n f : Nat} (E : Adjacency n) (hs : Symmetric E)
    (robust : RobustConnectivity E (2 * f)) (s d : Fin n) (distinct : s ≠ d) :
    ∃ c : PathTransmission.Config n f,
      c.source = s ∧ c.destination = d ∧ c.edge = E ∧
      PathTransmission.Valid c ∧ PathTransmission.InternallyDisjoint c ∧
      PathTransmission.InjectivePaths c :=
  exists_config E hs f robust s d distinct

namespace VertexConnectivityChecks

def K4 : Adjacency 4 := fun p q => decide (p ≠ q)

theorem K4_symmetric : Symmetric K4 := by
  intro p q
  simp [K4, ne_comm]

theorem K4_robust : RobustConnectivity K4 2 := by
  refine ⟨by decide, ?_⟩
  intro cut _ a b ha hb
  by_cases hab : a = b
  · subst b
    exact reachable_self K4 cut a
  · exact reachable_step K4 cut a ha (reachable_self K4 cut a) hb (by simp [K4, hab])

-- f=1 at the tight population boundary n=2f+2, through the complete equivalence.
example : (graph K4 K4_symmetric).IsVertexConnected 3 :=
  (robustConnectivity_iff_isVertexConnected K4 K4_symmetric 2).mp K4_robust

example : (certificate K4 K4_symmetric 1 K4_robust 0 3 (by decide)).config.edge = K4 :=
  (certificate K4 K4_symmetric 1 K4_robust 0 3 (by decide)).edge_eq

-- Universally quantified payloads, including none, arbitrary future bad traffic,
-- every delivery time after n-1, and every message-count prefix.
example {M : Type} [DecidableEq M] (e : PathTransmission.Environment 4 M) (input : Option M)
    (hs : e.good 0 = true) (hd : e.good 3 = true)
    (budget : ConsistentBroadcast.count (fun v => !e.good v) ≤ 1) :
    let c := (certificate K4 K4_symmetric 1 K4_robust 0 3 (by decide)).config
    (∀ t, 3 ≤ t → PathTransmission.decode 1 (PathTransmission.run c e input t 3) = input) ∧
      (∀ t, PathTransmission.messages c e input t ≤ 9) := by
  exact (transmission_guarantees K4 K4_symmetric 1 K4_robust 0 3 (by decide)
    e input hs hd budget).2

def C4 : Adjacency 4 := fun p q =>
  decide ((p.val + 1) % 4 = q.val ∨ (q.val + 1) % 4 = p.val)

theorem C4_symmetric : Symmetric C4 := by
  intro p q
  simp [C4, or_comm]

-- A finite, executable search of all masks and endpoint pairs supplies either
-- zero, one or two real hops; the unbounded reachability claim uses these witnesses.
theorem C4_one_cut : RobustConnectivity C4 1 := by
  have short : ∀ cut : Fin 4 → Bool, cutSize cut ≤ 1 →
      ∀ a b, cut a = false → cut b = false →
      a = b ∨ C4 a b = true ∨
        ∃ m, cut m = false ∧ C4 a m = true ∧ C4 m b = true := by decide
  refine ⟨by decide, ?_⟩
  intro cut budget a b ha hb
  rcases short cut budget a b ha hb with hab | edge | ⟨m, hm, ham, hmb⟩
  · subst b
    exact reachable_self C4 cut a
  · exact reachable_step C4 cut a ha (reachable_self C4 cut a) hb edge
  · exact reachable_step C4 cut a ha
      (reachable_step C4 cut a ha (reachable_self C4 cut a) hm ham) hb hmb

def oppositeCut : Fin 4 → Bool := fun p => decide (p = 1 ∨ p = 3)

example : cutSize oppositeCut = 2 ∧ oppositeCut 0 = false ∧ oppositeCut 2 = false := by decide

theorem C4_cut_disconnects : ¬ Reachable C4 oppositeCut 0 2 := by
  have noedge : ∀ p q, cutEdges C4 oppositeCut p q = false := by decide
  have only_source {t : Nat} {p : Fin 4}
      (w : Synchronous.Walk (cutEdges C4 oppositeCut) (fun p => p == 0) t p) : p = 0 := by
    induction w with
    | seed p hp => simpa using hp
    | wait _ ih => exact ih
    | hop _ edge _ => simp [noedge] at edge
  rintro ⟨t, w⟩
  have impossible := only_source w
  exact (by decide : (2 : Fin 4) ≠ 0) impossible

theorem C4_not_two_cuts : ¬ RobustConnectivity C4 2 := by
  intro h
  exact C4_cut_disconnects (h.2 oppositeCut (by decide) 0 2 (by decide) (by decide))

example : (graph C4 C4_symmetric).IsVertexConnected 2 :=
  (robustConnectivity_iff_isVertexConnected C4 C4_symmetric 1).mp C4_one_cut

example : ¬ (graph C4 C4_symmetric).IsVertexConnected 3 := by
  rw [← robustConnectivity_iff_isVertexConnected]
  exact C4_not_two_cuts

def withDiagonal : Adjacency 4 := fun _ _ => true
theorem withDiagonal_symmetric : Symmetric withDiagonal := by intro _ _; rfl

-- Boolean diagonals are ignored both by the graph and by robustness.
example : graph withDiagonal withDiagonal_symmetric = graph K4 K4_symmetric := by
  apply graph_eq_of_offDiagonal
  intro p q hpq
  simp [withDiagonal, K4, hpq]

example (k : Nat) : RobustConnectivity withDiagonal k ↔ RobustConnectivity K4 k := by
  apply robustConnectivity_congr _ _ withDiagonal_symmetric K4_symmetric
  intro p q hpq
  simp [withDiagonal, K4, hpq]

example : ¬ (graph withDiagonal withDiagonal_symmetric).Adj 0 0 := by simp

def noCut : Fin 4 → Bool := fun _ => false

theorem diagonal_and_wait :
    Synchronous.Walk (cutEdges withDiagonal noCut) (fun p => p == 0) 2 0 :=
  .wait (.hop (.seed 0 (by decide)) (by decide))

-- The preceding two time steps erase to graph reachability at one survivor.
example : ((graph withDiagonal withDiagonal_symmetric).induce (survivors noCut)).Reachable
    ⟨0, rfl⟩ ⟨0, rfl⟩ :=
  (reachable_iff_induce withDiagonal withDiagonal_symmetric noCut 0 0 rfl rfl).mp
    ⟨2, diagonal_and_wait⟩

-- All 16 four-vertex Boolean masks, with independently written expected sizes.
def masks : List (Fin 4 → Bool) :=
  (List.range 16).map fun bits p => bits.testBit p.val

example : ∀ cut : Fin 4 → Bool, cut ∈ masks := by decide

example : masks.map (fun cut => (cutSize cut, (cutFinset cut).card)) =
    [(0, 0), (1, 1), (1, 1), (2, 2), (1, 1), (2, 2), (2, 2), (3, 3),
     (1, 1), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (3, 3), (4, 4)] := by decide

example (X : Finset (Fin 4)) : cutSize (cutMask X) = X.card := cutSize_cutMask X

/-- Explicit walk witnesses, separate from the noncomputable Menger choice. -/
def threeWalks : Fin 3 → (graph K4 K4_symmetric).Walk 0 3 := fun i =>
  if i = 0 then .cons (by simp [K4]) .nil
  else if i = 1 then .cons (v := 1) (by simp [K4]) (.cons (by simp [K4]) .nil)
  else .cons (v := 2) (by simp [K4]) (.cons (by simp [K4]) .nil)

def threeRoutes : PathTransmission.Config 4 1 :=
  configOfWalks K4 K4_symmetric 1 0 3 threeWalks

example : (List.finRange 3).map threeRoutes.paths = [[0, 3], [0, 1, 3], [0, 2, 3]] := by decide
example : threeRoutes.source = 0 ∧ threeRoutes.destination = 3 ∧ threeRoutes.edge = K4 := by
  exact ⟨rfl, rfl, rfl⟩
example : PathTransmission.Valid threeRoutes := by decide
example : PathTransmission.InternallyDisjoint threeRoutes := by decide
example : PathTransmission.InjectivePaths threeRoutes := by decide

-- The support-to-list proof applies to this concrete witness family too.
example : PathTransmission.Valid threeRoutes := by
  apply configOfWalks_valid
  intro i
  simp only [threeWalks]
  split_ifs <;> simp [SimpleGraph.Walk.isPath_def]

def oneForgery : PathTransmission.Environment 4 Nat where
  good p := decide (p ≠ 1)
  faulty _ _ _ := [⟨1, 99⟩, ⟨1, 100⟩, ⟨99, 777⟩]

def delivered (input : Option Nat) (t : Nat) : List (Option Nat) :=
  (List.finRange 3).map (PathTransmission.run threeRoutes oneForgery input t 3)

example : ConsistentBroadcast.count (fun p => !oneForgery.good p) = 1 := by decide
example : oneForgery.good 0 = true ∧ oneForgery.good 3 = true := by decide
example : delivered (some 7) 3 = [some 7, some 99, some 7] := by decide
example : delivered (some 7) 5 = [some 7, some 99, some 7] := by decide
example : delivered none 3 = [none, some 99, none] := by decide
example : PathTransmission.decode 1 (PathTransmission.run threeRoutes oneForgery (some 7) 3 3) =
    some 7 := by decide
example : PathTransmission.decode 1 (PathTransmission.run threeRoutes oneForgery none 3 3) =
    none := by decide
example : PathTransmission.messages threeRoutes oneForgery (some 7) 5 = 4 := by decide
example : PathTransmission.messages threeRoutes oneForgery none 5 = 0 := by decide

-- Only the explicit family is evaluated; no evaluation of `certificate`.
#eval (delivered (some 7) 3,
  PathTransmission.decode 1 (PathTransmission.run threeRoutes oneForgery (some 7) 3 3),
  PathTransmission.messages threeRoutes oneForgery (some 7) 5)
#eval (delivered none 3,
  PathTransmission.decode 1 (PathTransmission.run threeRoutes oneForgery none 3 3),
  PathTransmission.messages threeRoutes oneForgery none 5)

end VertexConnectivityChecks

#print axioms Cslib.Algorithms.Lean.MaxFlow.isVertexConnected_iff_forall_exists_injective_internallyDisjoint
#print axioms cutSize_cutMask
#print axioms reachable_iff_induce
#print axioms robustConnectivity_iff_isVertexConnected
#print axioms configOfWalks_valid
#print axioms configOfWalks_injective
#print axioms exists_config
#print axioms certificate
#print axioms Certificate.transmission_guarantees
#print axioms transmission_guarantees
