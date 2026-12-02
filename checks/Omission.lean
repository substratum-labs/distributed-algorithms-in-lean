import DistributedAlgorithms
#print axioms DistributedAlgorithms.Omission.delivered_le_attempted
#print axioms DistributedAlgorithms.Omission.run_all_open
#print axioms DistributedAlgorithms.Omission.flood_iff_temporal_walk
#print axioms DistributedAlgorithms.Omission.costs_all_open
#print axioms DistributedAlgorithms.Omission.all_blocked_nonseed

open DistributedAlgorithms.Synchronous
open DistributedAlgorithms.Omission

def pathEdgeO (u v : Fin 3) : Bool := (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)
def seedO (v : Fin 3) : Bool := v.val == 0
-- The first edge is blocked in round 0 and opened from round 1 onward.
def delayed (t : Nat) (_u _v : Fin 3) : Bool := t != 0
example : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO delayed 1 1 = false := by decide
example : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO delayed 2 1 = true := by decide
example : DistributedAlgorithms.Synchronous.run (flood pathEdgeO) seedO 1 1 = true := by decide

-- The second edge opens before the first; both appear in the static union.
def reversed (t : Nat) (u v : Fin 3) : Bool :=
  (t == 0 && u.val == 1 && v.val == 2) || (t == 1 && u.val == 0 && v.val == 1)
def unionEdge (u v : Fin 3) : Bool := pathEdgeO u v && (reversed 0 u v || reversed 1 u v)
example : Walk unionEdge seedO 2 2 := by
  apply Walk.hop (u := 1)
  · apply Walk.hop (u := 0)
    · exact Walk.seed 0 (by decide)
    · decide
  · decide
example : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO reversed 2 2 = false := by decide
example : ¬ TemporalWalk pathEdgeO seedO reversed 2 2 := by
  intro h
  have h' := (flood_iff_temporal_walk pathEdgeO seedO reversed 2 2).mpr h
  have hfalse : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO reversed 2 2 = false := by decide
  rw [hfalse] at h'
  contradiction
example (t : Nat) : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO allBlocked t 1 = false :=
  all_blocked_nonseed pathEdgeO seedO 1 (by decide) t
example : attempted (flood pathEdgeO) seedO allBlocked 1 = 1 := by decide
example : delivered (flood pathEdgeO) seedO allBlocked 1 = 0 := by decide
example : DistributedAlgorithms.Omission.delivery (flood pathEdgeO) allOpen 0 seedO 0 2 = none := by decide
example : DistributedAlgorithms.Omission.delivery (flood pathEdgeO) allOpen 0 seedO 1 2 = none := by decide
example : DistributedAlgorithms.Omission.delivery (flood pathEdgeO) allBlocked 0 seedO 0 1 = none := by decide
example (t : Nat) : DistributedAlgorithms.Omission.run (flood pathEdgeO) seedO allOpen t =
    DistributedAlgorithms.Synchronous.run (flood pathEdgeO) seedO t := run_all_open _ _ _
example (t : Nat) : attempted (flood pathEdgeO) seedO allOpen t = messages (flood pathEdgeO) seedO t ∧
    delivered (flood pathEdgeO) seedO allOpen t = messages (flood pathEdgeO) seedO t := costs_all_open _ _ _
example (t : Nat) : ¬ TemporalWalk pathEdgeO seedO allBlocked t 1 := by
  intro walk
  have informed := (flood_iff_temporal_walk pathEdgeO seedO allBlocked t 1).mpr walk
  have blocked := all_blocked_nonseed pathEdgeO seedO 1 (by decide) t
  rw [blocked] at informed
  contradiction
