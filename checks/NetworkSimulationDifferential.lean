import DistributedAlgorithms.NetworkSimulation

/-! Executable physical runs for `checks/compiler_reference.py`.

CSV rows: n,f,bad,seed,rho, then n entries each for physical bases,
physical observations, good virtual bases, and good virtual observations.
Decisions are -1/0/1 for absent/false/true. Virtual entries are -1 off macro
boundaries and at faulty observers; physical ghost bases are still emitted.
The virtual execution uses the compiler's actual induced transcript.
-/

open DistributedAlgorithms ByzantineLower NetworkSimulation

private def config (n f : Nat) : MultiplexedTransmission.Config n f where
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

private def protocol (n : Nat) : Protocol n Nat Nat where
  init p bit := 5 * p.val + if bit then 1 else 0
  send s d t b := if (2 * s.val + d.val + t + b) % 7 = 0 then none
    else some ((b + 7 * t + 5 * s.val + 3 * d.val) % 29)
  next q t b received :=
    (11 * b + t + q.val +
      ((List.finRange n).map fun p => (p.val + 1) * (received p).getD 31).sum) % 37
  decide p t b := if (p.val + t) % 3 = 1 then none
    else some ((p.val + b + t) % 2 == 1)

/-- Every channel is forged on every hop, even after its scheduled arrival.
Unknown source/destination/route tags precede the genuine tags. A present
channel has conflicting duplicates; an omitted channel has no match at all.
Only the physical sender's envelope is supplied, never a decoded input. -/
private def hostilePackets (n f seed rho p q : Nat) :
    List (MultiplexedTransmission.Packet Nat) :=
  [⟨n, q, 0, 999⟩, ⟨p, n, 0, 998⟩, ⟨p, q, 2 * f + 1, 997⟩] ++
    (List.range n).flatMap fun s => (List.range n).flatMap fun d =>
      (List.range (2 * f + 1)).flatMap fun i =>
        if (rho + p + q + s + d + i + seed) % 4 = 0 then []
        else
          let v := (3 * rho + 5 * q + s + d + i + seed) % 29
          [⟨s, d, i, v⟩, ⟨s, d, i, v + 100⟩]

private def physicalRun (n f seed : Nat) (bad : Int) :
    Run n (List (MultiplexedTransmission.Packet Nat)) where
  input p := seed / 2 ^ p.val % 2 == 1
  good p := (Int.ofNat p.val) != bad
  faultyWire rho p q :=
    -- K4 routes finish by hop two. On hop three, alternate no envelope,
    -- an explicitly empty list, and late forged reports. None may overwrite
    -- a completed route, so all preserve the independent reference trace.
    if n = 4 ∧ rho % windowLength n = 2 then
      match (seed + rho + p.val + q.val) % 3 with
      | 0 => none
      | 1 => some []
      | _ => some (hostilePackets n f seed rho p.val q.val)
    else some (hostilePackets n f seed rho p.val q.val)

namespace CompilerDifferential

open ByzantineConnectivity

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Keep the array as data: a function-valued memo is eta-expanded by Lean's
compiler and would rebuild its array at every lookup. -/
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

/-- A finite cache with the original function retained outside its prefix. -/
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

abbrev CacheTable (n f : Nat) (M : Type v) :=
  Memo n (Memo n (Memo (2 * f + 1) (Option M)))

def cacheView (a : CacheTable n f M) : MultiplexedTransmission.LocalState n f M :=
  fun s d i => ((a.get s).get d).get i

/-- Materialize every source, destination, and route, including inert slots. -/
def freezeCache (a : MultiplexedTransmission.LocalState n f M) : CacheTable n f M :=
  memo fun s => memo fun d => memo (a s d)

theorem freezeCache_eq (a : MultiplexedTransmission.LocalState n f M) :
    cacheView (freezeCache a) = a := by
  funext s d i
  simp [cacheView, freezeCache, memo_eq]

structure FrozenLocal (n f : Nat) (S : Type u) (M : Type v) where
  base : S
  cache : CacheTable n f M

def FrozenLocal.view (a : FrozenLocal n f S M) : LocalState n f S M :=
  ⟨a.base, cacheView a.cache⟩

def freezeLocal (a : LocalState n f S M) : FrozenLocal n f S M :=
  ⟨a.base, freezeCache a.cache⟩

theorem freezeLocal_eq (a : LocalState n f S M) : (freezeLocal a).view = a := by
  simp [FrozenLocal.view, freezeLocal, freezeCache_eq]

abbrev StateTable (n f : Nat) (S : Type u) (M : Type v) :=
  Memo n (FrozenLocal n f S M)

def stateView (a : StateTable n f S M) : Fin n → LocalState n f S M :=
  fun q => (a.get q).view

def freezeStates (a : Fin n → LocalState n f S M) : StateTable n f S M :=
  memo fun q => freezeLocal (a q)

theorem freezeStates_eq (a : Fin n → LocalState n f S M) :
    stateView (freezeStates a) = a := by
  funext q
  simp [stateView, freezeStates, memo_eq, freezeLocal_eq]

variable [DecidableEq M]

/-- Execute the actual network inbox and local method, sharing each envelope
across all channel lookups, then fully freeze the resulting local states. -/
def physicalNext (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (rho : Nat)
    (old : StateTable n f S M) : StateTable n f S M :=
  let received := memo fun q =>
    memo (networkInbox c.edge (compiled P c) r rho (stateView old) q)
  freezeStates fun q => localStep P c q rho (stateView old q) (received.get q).get

theorem physicalNext_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (rho : Nat)
    (old : StateTable n f S M) :
    stateView (physicalNext P c r rho old) = fun q =>
      localStep P c q rho (stateView old q)
        (networkInbox c.edge (compiled P c) r rho (stateView old) q) := by
  simp only [physicalNext, freezeStates_eq, memo_eq]

def memoPhysical (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) : Nat → StateTable n f S M
  | 0 => freezeStates fun q => (masked c.edge (compiled P c)).init q (r.input q)
  | rho + 1 =>
    let old := memoPhysical P c r rho
    physicalNext P c r rho old

theorem memoPhysical_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (rho : Nat) :
    stateView (memoPhysical P c r rho) = physicalState P c r rho := by
  induction rho with
  | zero => simp only [memoPhysical, freezeStates_eq]; rfl
  | succ rho ih =>
    rw [memoPhysical, physicalNext_eq, ih]
    funext q
    exact (physicalState_succ P c r rho q).symm

def preResetView (a : Memo n (CacheTable n f M)) :
    Fin n → MultiplexedTransmission.LocalState n f M :=
  fun q => cacheView (a.get q)

/-- The last actual hop, before localStep replaces the cache at a boundary. -/
def memoPreReset (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (t : Nat) :
    Memo n (CacheTable n f M) :=
  let rho := t * windowLength n + (windowLength n - 1)
  let old := memoPhysical P c r rho
  let received := memo fun q =>
    memo (networkInbox c.edge (compiled P c) r rho (stateView old) q)
  memo fun q => freezeCache (postHop c q rho (stateView old q) (received.get q).get)

theorem memoPreReset_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (t : Nat) :
    preResetView (memoPreReset P c r t) = preReset P c r t := by
  funext q
  simp only [preResetView, memoPreReset, memo_eq, freezeCache_eq, memoPhysical_eq]
  rfl

/-- Cache the decoded faulty transcript as data as well, including both node
indices. The fallback preserves the exact total run beyond the tested windows. -/
def memoInducedRun (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (windows : Nat) : Run n M :=
  let transcript := memoPrefix windows fun t =>
    let after := memoPreReset P c r t
    memo fun s => memo fun d => PathTransmission.decode f (preResetView after d s d)
  { input := r.input
    good := r.good
    faultyWire := fun t s d => ((transcript.get t).get s).get d }

theorem memoInducedRun_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (windows : Nat) :
    memoInducedRun P c r windows = inducedRun P c r := by
  simp only [memoInducedRun, memoPrefix_eq, memo_eq, memoPreReset_eq]
  rfl

/-- The virtual run also uses the actual protocol methods and inbox. Its
recursive result is an array, so the previous round is computed only once. -/
def memoState (P : Protocol n S M) (r : Run n M) : Nat → Memo n S
  | 0 => memo fun q => P.init q (r.input q)
  | t + 1 =>
    let old := memoState P r t
    let received := memo fun q => memo (inbox P r t old.get q)
    memo fun q => P.next q t (old.get q) (received.get q).get

omit [DecidableEq M] in
theorem memoState_eq (P : Protocol n S M) (r : Run n M) (t : Nat) :
    (memoState P r t).get = state P r t := by
  induction t with
  | zero => simp only [memoState, memo_eq]; rfl
  | succ t ih =>
    simp only [memoState, memo_eq, ih]
    rfl

theorem physical_observe_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (rho : Nat) (q : Fin n) :
    (masked c.edge (compiled P c)).decide q rho (stateView (memoPhysical P c r rho) q) =
      observe (masked c.edge (compiled P c)) r rho q := by
  rw [memoPhysical_eq]
  rfl

theorem virtual_observe_eq (P : Protocol n S M) (c : MultiplexedTransmission.Config n f)
    (r : Run n (List (MultiplexedTransmission.Packet M))) (windows t : Nat) (q : Fin n) :
    P.decide q t ((memoState P (memoInducedRun P c r windows) t).get q) =
      observe P (inducedRun P c r) t q := by
  rw [memoState_eq, memoInducedRun_eq]
  rfl

end CompilerDifferential

open CompilerDifferential

private def encodeDecision : Option Bool → Int
  | none => -1
  | some false => 0
  | some true => 1

def main : IO Unit := do
  for n in [2, 3, 4] do
    let f := if n = 4 then 1 else 0
    let c := config n f
    let P := protocol n
    for bad in (if n = 4 then [-1, 0, 2] else [-1] : List Int) do
      for seed in [:8] do
        let r := physicalRun n f seed bad
        let physical := memoPrefix (3 * windowLength n + 1) (memoPhysical P c r)
        let replay := memoInducedRun P c r 3
        let virtual := memoPrefix 4 (memoState P replay)
        for rho in [:3 * windowLength n + 1] do
          let actual := stateView (physical.get rho)
          let bases := (List.finRange n).map fun q => Int.ofNat (actual q).base
          let observations := (List.finRange n).map fun q =>
            encodeDecision ((ByzantineConnectivity.masked c.edge (compiled P c)).decide
              q rho (actual q))
          let virtualBases := (List.finRange n).map fun q =>
            if rho % windowLength n = 0 && r.good q then
              Int.ofNat ((virtual.get (rho / windowLength n)).get q)
            else -1
          let virtualObservations := (List.finRange n).map fun q =>
            if rho % windowLength n = 0 && r.good q then
              encodeDecision (P.decide q (rho / windowLength n)
                ((virtual.get (rho / windowLength n)).get q))
            else -1
          let header := [Int.ofNat n, Int.ofNat f, bad, Int.ofNat seed, Int.ofNat rho]
          IO.println (String.intercalate "," ((header ++ bases ++ observations ++
            virtualBases ++ virtualObservations).map toString))
