import DistributedAlgorithms.PolyByz
import DistributedAlgorithms.ConsistentTraffic
import DistributedAlgorithms.PolyByzTraffic

namespace DistributedAlgorithms.PolyByz
open ConsistentBroadcast
variable {n : Nat}

/-- A sized, eagerly materialized finite table. -/
abbrev Table (n : Nat) (α : Type) := { a : Array α // a.size = n }

def materialize (g : Fin n → α) : Table n α := ⟨Array.ofFn g, by simp⟩
def lookup (a : Table n α) (i : Fin n) : α := a.1[i.val]'(by simp [a.2])
@[simp] theorem lookup_materialize (g : Fin n → α) (i : Fin n) : lookup (materialize g) i = g i := by
  simp [lookup, materialize]

@[simp] theorem lookup_materialize_fn (g : Fin n → α) : lookup (materialize g) = g := by
  funext i; simp

def fastStep (e : Execution n Unit) (f k : Nat) (s : State n) : State n :=
  let emits := materialize (emit e f k s)
  let seen := materialize fun q => materialize fun p => s.seen q p ||
    (if e.good p then lookup emits p else decide (.echo e.tag ∈ e.faulty (e.tag.round+k+1) p q))
  let echoed := materialize fun p => s.echoed p || lookup emits p
  let accepted := materialize fun q => s.accepted q || decide (n-f ≤ count (lookup (lookup seen q)))
  ⟨lookup echoed, fun q => lookup (lookup seen q), lookup accepted⟩

theorem port_eq (e : Execution n Unit) (f k : Nat) (s : State n) (p q : Fin n) :
    (if e.good p then emit e f k s p else decide (.echo e.tag ∈ e.faulty (e.tag.round+k+1) p q)) = echoPort e f k s p q := by
  simp only [echoPort]
  split <;> simp_all

@[simp] theorem fastStep_eq (e : Execution n Unit) (f k : Nat) (s : State n) :
    fastStep e f k s = step e f k s := by
  simp only [fastStep, lookup_materialize, lookup_materialize_fn, step, port_eq]

def fastRun (e : Execution n Unit) (f : Nat) : Nat → State n
  | 0 => ⟨fun _ => false, fun _ _ => false, fun _ => false⟩
  | k+1 => fastStep e f k (fastRun e f k)

@[simp] theorem fastRun_eq (e : Execution n Unit) (f k : Nat) : fastRun e f k = run e f k := by
  induction k with
  | zero => simp [fastRun, run]
  | succ k ih => simp [fastRun, run, ih]

/-- Absolute-time acceptance using the materialized broadcast state. -/
def fastAccepted (e : Execution n Unit) (f t : Nat) (q : Fin n) : Bool :=
  if e.tag.round ≤ t then (fastRun e f (t-e.tag.round)).accepted q else false

@[simp] theorem fastAccepted_eq (e : Execution n Unit) (f t : Nat) (q : Fin n) :
    fastAccepted e f t q = acceptedBy e f t q := by
  simp [fastAccepted, acceptedBy]

def fastKnowsTable (w : Network n) (f : Nat) (past : List (StageEntry n)) (t : Nat) : Table n (Table n Bool) :=
  let results := past.map fun s => materialize fun p =>
    let e := instanceFor w s p
    if e.tag.round ≤ t then
      let state := fastRun e f (t-e.tag.round)
      materialize state.accepted
    else materialize fun _ => false
  materialize fun q => materialize fun p => results.any fun row => lookup (lookup row p) q

def fastKnows (w : Network n) (f : Nat) (past : List (StageEntry n)) (t : Nat) : Fin n → Fin n → Bool :=
  fun q p => lookup (lookup (fastKnowsTable w f past t) q) p

@[simp] theorem fastKnows_eq (w : Network n) (f : Nat) (past : List (StageEntry n)) (t : Nat) :
    fastKnows w f past t = knows w f past t := by
  funext q p
  simp only [fastKnows, fastKnowsTable, knows, lookup_materialize, List.any_map, Function.comp_def]
  congr 1
  funext s
  by_cases h : (instanceFor w s p).tag.round ≤ t <;> simp [acceptedBy, h]

def fastActivateTable (w : Network n) (f s : Nat) (past : List (StageEntry n)) : Table n Bool :=
  let sources := fastKnowsTable w f past (2*s)
  materialize fun p => w.good p && !(past.any fun a => a.2 p) &&
    (if s=0 then w.input p else decide (f+s ≤ count (lookup (lookup sources p))))

def fastActivate (w : Network n) (f s : Nat) (past : List (StageEntry n)) : Fin n → Bool :=
  lookup (fastActivateTable w f s past)

@[simp] theorem fastActivate_eq (w : Network n) (f s : Nat) (past : List (StageEntry n)) :
    fastActivate w f s past = activate w f s past := by
  funext p
  change _ = _
  have h := congrFun (fastKnows_eq w f past (2*s)) p
  change lookup (lookup (fastKnowsTable w f past (2*s)) p) = knows w f past (2*s) p at h
  simp [fastActivate, fastActivateTable, activate, h]

def fastStages (w : Network n) (f : Nat) : Nat → List (StageEntry n)
  | 0 => []
  | s+1 =>
    let past := fastStages w f s
    let a := fastActivateTable w f s past
    past ++ [(s, lookup a)]

@[simp] theorem fastStages_eq (w : Network n) (f s : Nat) : fastStages w f s = stages w f s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [fastStages, stages, ih]
    exact congrArg (fun x => stages w f s ++ [(s, x)]) (fastActivate_eq w f s (stages w f s))

def fastFired (w : Network n) (f s : Nat) : Fin n → Bool :=
  fastActivate w f s (fastStages w f s)

@[simp] theorem fastFired_eq (w : Network n) (f s : Nat) : fastFired w f s = fired w f s := by
  simp [fastFired, fired]

def fastKnown (w : Network n) (f t : Nat) : Fin n → Fin n → Bool :=
  fastKnows w f (fastStages w f (f+1)) t

@[simp] theorem fastKnown_eq (w : Network n) (f t : Nat) : fastKnown w f t = known w f t := by
  simp [fastKnown, known, sourceAt]

/-- Retain this table when querying several processes. -/
def fastKnownTable (w : Network n) (f t : Nat) : Table n (Table n Bool) :=
  fastKnowsTable w f (fastStages w f (f+1)) t

@[simp] theorem fastKnownTable_eq (w : Network n) (f t : Nat) (q p : Fin n) :
    lookup (lookup (fastKnownTable w f t) q) p = known w f t q p := by
  simpa [fastKnownTable, fastKnows, fastKnown] using congrFun (congrFun (fastKnown_eq w f t) q) p

def fastDecisionTable (w : Network n) (f : Nat) : Table n Bool :=
  let sources := fastKnownTable w f (2*(f+1))
  materialize fun q => decide (2*f+1 ≤ count (lookup (lookup sources q)))

def fastDecision (w : Network n) (f : Nat) : Fin n → Bool :=
  lookup (fastDecisionTable w f)

@[simp] theorem fastDecision_eq (w : Network n) (f : Nat) : fastDecision w f = decision w f := by
  funext q
  simp [fastDecision, fastDecisionTable, decision, funext (fastKnownTable_eq w f (2*(f+1)) q)]

def fastDecisionAt (w : Network n) (f t : Nat) (q : Fin n) : Option Bool :=
  if t < 2*(f+1) then none else some (fastDecision w f q)

@[simp] theorem fastDecisionAt_eq (w : Network n) (f t : Nat) (q : Fin n) :
    fastDecisionAt w f t q = decisionAt w f t q := by
  simp [fastDecisionAt, decisionAt]

def fastDecisionAtTable (w : Network n) (f t : Nat) : Table n (Option Bool) :=
  if t < 2*(f+1) then materialize fun _ => none
  else
    let decisions := fastDecisionTable w f
    materialize fun q => some (lookup decisions q)

@[simp] theorem fastDecisionAtTable_eq (w : Network n) (f t : Nat) (q : Fin n) :
    lookup (fastDecisionAtTable w f t) q = decisionAt w f t q := by
  by_cases h : t < 2*(f+1) <;>
    simp [fastDecisionAtTable, decisionAt, h, ← fastDecision_eq, fastDecision]

/-- Exact honest physical copies for a single materialized tag. -/
def fastTagCost (e : Execution n Unit) (f t : Nat) : Nat :=
  let state := fastRun e f (t-e.tag.round)
  initCost e t + count (fun p => e.good p && state.echoed p) * (n-1)

theorem fastTagCost_eq (e : Execution n Unit) (f t : Nat) :
    fastTagCost e f t = wireInits e t + wireEchoes e f (t-e.tag.round) := by
  simp [fastTagCost, wire_inits_eq, wire_echoes_eq, physical_echo_cost_eq, echoCost]

/-- Total physical copies for every stage and origin through the given boundary. -/
def fastTraffic (w : Network n) (f t : Nat) : Nat :=
  let ss := fastStages w f (f+1)
  (ss.map fun s => ((List.finRange n).map fun p =>
    fastTagCost (instanceFor w s p) f t).sum).sum

/-- The direct measurement uses the original stages and per-port accounting. -/
def measuredTraffic (w : Network n) (f t : Nat) : Nat :=
  ((stages w f (f+1)).map fun s => ((List.finRange n).map fun p =>
    let e := instanceFor w s p
    wireInits e t + wireEchoes e f (t-e.tag.round)).sum).sum

theorem fastTraffic_eq_measured (w : Network n) (f t : Nat) :
    fastTraffic w f t = measuredTraffic w f t := by
  simp [fastTraffic, measuredTraffic, fastTagCost_eq]

theorem stages_as_range (w : Network n) (f s : Nat) :
    stages w f s = (List.range s).map (fun i => (i, fired w f i)) := by
  induction s with
  | zero => rfl
  | succ s ih => simp [stages, List.range_succ, ih, fired]

theorem fastTraffic_eq_traffic (w : Network n) (f t : Nat) :
    fastTraffic w f t = traffic w f t := by
  rw [fastTraffic_eq_measured]
  simp [measuredTraffic, traffic, stages_as_range, List.map_map, Function.comp_def, instanceFor]

end DistributedAlgorithms.PolyByz
