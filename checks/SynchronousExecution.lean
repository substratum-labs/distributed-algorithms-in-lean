import DistributedAlgorithms.SynchronousExecution

open DistributedAlgorithms.Synchronous
open DistributedAlgorithms.Synchronous.Execution

#print axioms trace_legal
#print axioms legal_boundary_eq
#print axioms legal_slot_eq
#print axioms ViewEq.boundary_eq
#print axioms ViewEq.outgoing_eq
#print axioms messageCost_trace
#print axioms FirstCompletion.unique

def viewEdge (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 3 && v == 0)

def oneSeed (u : Fin 4) : Bool := u == 0
def twoSeeds (u : Fin 4) : Bool := u == 0 || u == 3
def emptyInput (_ : Fin 4) : Bool := false
def started := trace (flood viewEdge) oneSeed
def extra := trace (flood viewEdge) twoSeeds
def silent := trace (flood viewEdge) emptyInput
abbrev lastInformed (s : Fin 4 → Bool) : Prop := s 2 = true

example : ViewEq (fun v => v = 2) started silent 1 := by
  constructor
  · intro v hv
    subst v
    decide
  · intro t ht v hv
    have h : t = 0 := by omega
    subst t
    subst v
    have same : ∀ u : Fin 4, started.inbox 0 2 u = silent.inbox 0 2 u := by decide
    exact funext same

example : started.boundary 2 2 ≠ silent.boundary 2 2 := by decide
example : started.boundary 0 0 ≠ silent.boundary 0 0 := by decide

example : FirstCompletion started lastInformed 2 := by
  constructor
  · decide
  · intro t ht
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with h | h <;> subst t <;> decide

example : FirstCompletion extra lastInformed 2 := by
  constructor
  · decide
  · intro t ht
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with h | h <;> subst t <;> decide

example : messageCost started 2 = 3 := by decide
example : messageCost extra 2 = 5 := by decide
example : messageCost started 3 = 5 := by decide
example : messageCost silent 2 = 0 := by decide
