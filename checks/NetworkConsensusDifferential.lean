import DistributedAlgorithms.NetworkConsensus

/-! Executable differential driver for `checks/consensus_reference.py`.

The default mode emits complete-network CSV rows in this order:
  n,f,bad,seed,mode,default,t,q,observation,tree slots...
`physical` emits:
  n,f,bad,seed,default,rho,q,observation,tree slots...
There is no textual header. Slots use `StoppingTree.paths` in increasing depth,
then [0,0] and n+1 copies of 0. Absent/false/true are -1/0/1.

All nodes, including faulty ghosts, execute the actual local protocol. The
array-backed views below have unconditional extensional equality proofs; the
finite tree table has an exact fallback on every other label. No wholeHistory
replay, correctness theorem, or reference result supplies any output value.
-/

open DistributedAlgorithms ByzantineLower ByzantineConnectivity NetworkSimulation
open NetworkConsensus

namespace ConsensusDifferential

/-- Same explicit configuration as the accepted compiler differential: K4
has loops and three routes, while n=2,3 use the loop-free undirected line. -/
def config (n f : Nat) : MultiplexedTransmission.Config n f where
  edge p q := if n = 4 then true else p.val + 1 == q.val || q.val + 1 == p.val
  paths s d i :=
    if s = d then [s]
    else if n = 4 then
      if i.val = 0 then [s, d]
      else [s, ((List.finRange n).filter (fun p => p != s && p != d)).getD
        (i.val - 1) s, d]
    else if s.val < d.val then
      (List.finRange n).filter fun p => decide (s.val ≤ p.val ∧ p.val ≤ d.val)
    else
      ((List.finRange n).filter fun p => decide (d.val ≤ p.val ∧ p.val ≤ s.val)).reverse

/-- Sending round, sender, receiver, seed, mode: exactly the Python wire
ordering. Reversal, duplicates, missing/extra keys, and valid null bundles
remain raw packets for the actual protocol's whole-packet parser. -/
def hostile (n t : Nat) (sender receiver : Fin n) (seed mode : Nat) :
    Option (Message n) :=
  let entries := ((StoppingTree.paths n t).filter (fun path => sender ∉ path)).map
    fun path =>
      let total := (path.map Fin.val).sum
      (path, if (total + t + sender.val + receiver.val + seed) % 3 = 0 then none
        else some ((total + t + 2 * sender.val + receiver.val + seed) % 2 == 1))
  match mode with
  | 0 => none
  | 1 => some []
  | 2 => some entries
  | 3 => some entries.reverse
  | 4 => some (entries ++ entries.take 1)
  | 5 => some (entries.drop 1)
  | 6 => some (entries ++ [([sender, sender], some true)])
  | 7 => some (entries.map fun entry => (entry.1, none))
  | _ => none

def virtualRun (n seed mode : Nat) (bad : Int) : Run n (Message n) where
  input p := seed / 2 ^ p.val % 2 == 1
  good p := (Int.ofNat p.val) != bad
  faultyWire t p q := hostile n t p q seed mode

/-- Every virtual channel appears at every bad physical port when its hostile
payload is present. Unknown tags precede the matching packets; each first
payload has a conflicting second match, even when the first payload is [].
Completed routes must ignore these envelopes after their scheduled hop. -/
def hostilePackets (n f seed rho : Nat) (p q : Fin n) : PhysicalMessage n :=
  [⟨n, q.val, 0, []⟩, ⟨p.val, n, 0, []⟩, ⟨p.val, q.val, 2 * f + 1, []⟩] ++
    (List.finRange n).flatMap fun s => (List.finRange n).flatMap fun d =>
      (List.range (2 * f + 1)).flatMap fun i =>
        let mode := (seed + rho + p.val + 2 * q.val + s.val + d.val + i) % 8
        match hostile n (rho / (n - 1)) s d (seed + rho + q.val + i) mode with
        | none => []
        | some payload =>
          let conflict := if payload.isEmpty then [([], some true)] else []
          [⟨s.val, d.val, i, payload⟩, ⟨s.val, d.val, i, conflict⟩]

def physicalRun (n f seed : Nat) (bad : Int) : Run n (PhysicalMessage n) where
  input p := seed / 2 ^ p.val % 2 == 1
  good p := (Int.ofNat p.val) != bad
  faultyWire rho p q := some (hostilePackets n f seed rho p q)

def labels (n : Nat) : List (List (Fin n)) :=
  (List.range (n + 1)).flatMap (StoppingTree.paths n) ++
    match (List.finRange n).head? with
    | none => []
    | some zero => [[zero, zero], List.replicate (n + 1) zero]

universe u v
variable {n f : Nat}

/-- Keep materialized arrays as data, not eta-expanded function-valued memos.
These finite-index/cache helpers are adapted from NetworkSimulationDifferential. -/
structure Memo (k : Nat) (α : Type u) where
  data : Array α
  size_eq : data.size = k

def Memo.get {k : Nat} {α : Type u} (a : Memo k α) (i : Fin k) : α :=
  a.data[i.val]'(by simpa only [a.size_eq] using i.isLt)

def memo {k : Nat} {α : Type u} (g : Fin k → α) : Memo k α :=
  ⟨Array.ofFn g, by simp⟩

theorem memo_eq {k : Nat} {α : Type u} (g : Fin k → α) : (memo g).get = g := by
  funext i
  simp [memo, Memo.get]

structure Prefix (α : Type u) where
  size : Nat
  values : Memo size α
  rest : Nat → α

def Prefix.get {α : Type u} (a : Prefix α) (i : Nat) : α :=
  if h : i < a.size then a.values.get ⟨i, h⟩ else a.rest i

def memoPrefix {α : Type u} (k : Nat) (g : Nat → α) : Prefix α :=
  ⟨k, memo (fun i : Fin k => g i.val), g⟩

theorem memoPrefix_eq {α : Type u} (k : Nat) (g : Nat → α) :
    (memoPrefix k g).get = g := by
  funext i
  simp [Prefix.get, memoPrefix, memo_eq]

/-- Values, keys, and the exact fallback are stored together as actual data.
The equality below does not assume that a queried label is in this table,
that labels are admissible, or that this is an honest observer's tree. -/
structure FrozenTree (n : Nat) where
  keys : List (List (Fin n))
  values : Memo keys.length (Option Bool)
  rest : Tree n

def FrozenTree.view (a : FrozenTree n) : Tree n := fun label =>
  if h : a.keys.idxOf label < a.keys.length then
    a.values.get ⟨a.keys.idxOf label, h⟩
  else a.rest label

def freezeTree (keys : List (List (Fin n))) (tree : Tree n) : FrozenTree n :=
  ⟨keys, memo (fun i : Fin keys.length => tree keys[i.val]), tree⟩

theorem freezeTree_eq (keys : List (List (Fin n))) (tree : Tree n) :
    (freezeTree keys tree).view = tree := by
  funext label
  simp only [FrozenTree.view, freezeTree, memo_eq]
  split
  · simp only [List.getElem_idxOf]
  · rfl

abbrev TreeStates (n : Nat) := Memo n (FrozenTree n)

def treeStatesView (a : TreeStates n) : Fin n → Tree n := fun q => (a.get q).view

def freezeTrees (keys : List (List (Fin n))) (a : Fin n → Tree n) : TreeStates n :=
  memo fun q => freezeTree keys (a q)

theorem freezeTrees_eq (keys : List (List (Fin n))) (a : Fin n → Tree n) :
    treeStatesView (freezeTrees keys a) = a := by
  funext q
  simp only [treeStatesView, freezeTrees, memo_eq, freezeTree_eq]

/-- Actual ByzantineLower.inbox and Protocol.next, with envelopes and every
finite tree entry evaluated once per new state. -/
def virtualNext (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (r : Run n (Message n)) (t : Nat) (old : TreeStates n) : TreeStates n :=
  let received := memo fun q => memo (inbox P r t (treeStatesView old) q)
  freezeTrees keys fun q => P.next q t (treeStatesView old q) (received.get q).get

theorem virtualNext_eq (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (r : Run n (Message n)) (t : Nat) (old : TreeStates n) :
    treeStatesView (virtualNext keys P r t old) = fun q =>
      P.next q t (treeStatesView old q) (inbox P r t (treeStatesView old) q) := by
  simp only [virtualNext, freezeTrees_eq, memo_eq]

def memoState (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (r : Run n (Message n)) : Nat → TreeStates n
  | 0 => freezeTrees keys fun q => P.init q (r.input q)
  | t + 1 => virtualNext keys P r t (memoState keys P r t)

theorem memoState_eq (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (r : Run n (Message n)) (t : Nat) :
    treeStatesView (memoState keys P r t) = state P r t := by
  induction t with
  | zero => simp only [memoState, freezeTrees_eq]; rfl
  | succ t ih =>
    rw [memoState, virtualNext_eq, ih]
    rfl

abbrev CacheTable (n f : Nat) (M : Type v) :=
  Memo n (Memo n (Memo (2 * f + 1) (Option M)))

def cacheView {M : Type v} (a : CacheTable n f M) :
    MultiplexedTransmission.LocalState n f M := fun s d i => ((a.get s).get d).get i

def freezeCache {M : Type v} (a : MultiplexedTransmission.LocalState n f M) :
    CacheTable n f M := memo fun s => memo fun d => memo (a s d)

theorem freezeCache_eq {M : Type v} (a : MultiplexedTransmission.LocalState n f M) :
    cacheView (freezeCache a) = a := by
  funext s d i
  simp only [cacheView, freezeCache, memo_eq]

structure FrozenLocal (n f : Nat) where
  base : FrozenTree n
  cache : CacheTable n f (Message n)

def FrozenLocal.view (a : FrozenLocal n f) : PhysicalState n f :=
  ⟨a.base.view, cacheView a.cache⟩

def freezeLocal (keys : List (List (Fin n))) (a : PhysicalState n f) : FrozenLocal n f :=
  ⟨freezeTree keys a.base, freezeCache a.cache⟩

theorem freezeLocal_eq (keys : List (List (Fin n))) (a : PhysicalState n f) :
    (freezeLocal keys a).view = a := by
  simp only [FrozenLocal.view, freezeLocal, freezeTree_eq, freezeCache_eq]

abbrev PhysicalStates (n f : Nat) := Memo n (FrozenLocal n f)

def physicalView (a : PhysicalStates n f) : Fin n → PhysicalState n f :=
  fun q => (a.get q).view

def freezeStates (keys : List (List (Fin n))) (a : Fin n → PhysicalState n f) :
    PhysicalStates n f := memo fun q => freezeLocal keys (a q)

theorem freezeStates_eq (keys : List (List (Fin n))) (a : Fin n → PhysicalState n f) :
    physicalView (freezeStates keys a) = a := by
  funext q
  simp only [physicalView, freezeStates, memo_eq, freezeLocal_eq]

/-- The actual masked network inbox, compiled sends, and localStep. Both the
new base trees and every local relay-cache slot are frozen before the next hop. -/
def physicalNext (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (c : MultiplexedTransmission.Config n f) (r : Run n (PhysicalMessage n))
    (rho : Nat) (old : PhysicalStates n f) : PhysicalStates n f :=
  let received := memo fun q =>
    memo (networkInbox c.edge (compiled P c) r rho (physicalView old) q)
  freezeStates keys fun q => localStep P c q rho (physicalView old q) (received.get q).get

theorem physicalNext_eq (keys : List (List (Fin n)))
    (P : Protocol n (Tree n) (Message n)) (c : MultiplexedTransmission.Config n f)
    (r : Run n (PhysicalMessage n)) (rho : Nat) (old : PhysicalStates n f) :
    physicalView (physicalNext keys P c r rho old) = fun q =>
      localStep P c q rho (physicalView old q)
        (networkInbox c.edge (compiled P c) r rho (physicalView old) q) := by
  simp only [physicalNext, freezeStates_eq, memo_eq]

def memoPhysical (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (c : MultiplexedTransmission.Config n f) (r : Run n (PhysicalMessage n)) :
    Nat → PhysicalStates n f
  | 0 => freezeStates keys fun q => (masked c.edge (compiled P c)).init q (r.input q)
  | rho + 1 => physicalNext keys P c r rho (memoPhysical keys P c r rho)

theorem memoPhysical_eq (keys : List (List (Fin n))) (P : Protocol n (Tree n) (Message n))
    (c : MultiplexedTransmission.Config n f) (r : Run n (PhysicalMessage n)) (rho : Nat) :
    physicalView (memoPhysical keys P c r rho) = physicalState P c r rho := by
  induction rho with
  | zero => simp only [memoPhysical, freezeStates_eq]; rfl
  | succ rho ih =>
    rw [memoPhysical, physicalNext_eq, ih]
    funext q
    exact (physicalState_succ P c r rho q).symm

/-- Output observations are actual protocol decisions on the actual states.
Both equalities hold for faulty ghosts and without a fault-budget premise. -/
theorem virtual_observe_eq (keys : List (List (Fin n)))
    (P : Protocol n (Tree n) (Message n)) (r : Run n (Message n)) (t : Nat) (q : Fin n) :
    P.decide q t (treeStatesView (memoState keys P r t) q) = observe P r t q := by
  rw [memoState_eq]
  rfl

theorem physical_observe_eq (keys : List (List (Fin n)))
    (P : Protocol n (Tree n) (Message n)) (c : MultiplexedTransmission.Config n f)
    (r : Run n (PhysicalMessage n)) (rho : Nat) (q : Fin n) :
    (masked c.edge (compiled P c)).decide q rho
      (physicalView (memoPhysical keys P c r rho) q) =
      observe (masked c.edge (compiled P c)) r rho q := by
  rw [memoPhysical_eq]
  rfl

def encode : Option Bool → Int
  | none => -1
  | some false => 0
  | some true => 1

def emit (header : List Int) (observation : Option Bool) (tree : Tree n)
    (keys : List (List (Fin n))) : IO Unit :=
  IO.println (String.intercalate ","
    ((header ++ [encode observation] ++ keys.map (fun label => encode (tree label))).map toString))

def completeOutput : IO Unit := do
  for n in [2, 3, 4] do
    let f := if n = 4 then 1 else 0
    let keys := labels n
    for bad in (if n = 4 then [-1, 0, 1, 2, 3] else [-1] : List Int) do
      for seed in [:2 ^ n] do
        for mode in (if n = 4 then List.range 8 else [2]) do
          for default in [false, true] do
            let P := eigProtocol (n := n) default f
            let r := virtualRun n seed mode bad
            let history := memoPrefix (n + 1) (memoState keys P r)
            for t in [:n + 1] do
              let actual := treeStatesView (history.get t)
              for q in List.finRange n do
                emit [Int.ofNat n, Int.ofNat f, bad, Int.ofNat seed, Int.ofNat mode,
                  if default then 1 else 0, Int.ofNat t, Int.ofNat q.val]
                  (P.decide q t (actual q)) (actual q) keys

def physicalOutput : IO Unit := do
  for n in [2, 3, 4] do
    let f := if n = 4 then 1 else 0
    let c := config n f
    let keys := labels n
    for bad in (if n = 4 then [-1, 0, 1, 2, 3] else [-1] : List Int) do
      for seed in [:2 ^ n] do
        for default in [false, true] do
          let P := eigProtocol (n := n) default f
          let r := physicalRun n f seed bad
          let history := memoPrefix (3 * windowLength n + 1) (memoPhysical keys P c r)
          for rho in [:3 * windowLength n + 1] do
            let actual := physicalView (history.get rho)
            for q in List.finRange n do
              emit [Int.ofNat n, Int.ofNat f, bad, Int.ofNat seed,
                if default then 1 else 0, Int.ofNat rho, Int.ofNat q.val]
                ((masked c.edge (compiled P c)).decide q rho (actual q)) (actual q).base keys

end ConsensusDifferential

/-- One driver, two contractual output modes. -/
def main (args : List String) : IO Unit :=
  match args with
  | [] => ConsensusDifferential.completeOutput
  | ["physical"] => ConsensusDifferential.physicalOutput
  | _ => throw (IO.userError "usage: NetworkConsensusDifferential.lean [physical]")
