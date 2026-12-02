import DistributedAlgorithms.ByzantineEarly
import Lean.Data.Json

/-! The received sender slots and local decisions for concrete three-round phases. -/
namespace ByzantineEarlyTrace

open Lean (Json toJson)
open DistributedAlgorithms

def params (c : Nat) : Nat × Nat × List Nat :=
  match c with
  | 0 => (4, 1, [])
  | 1 | 2 => (4, 1, [0])
  | 3 => (4, 1, [2])
  | 4 => (7, 2, [0])
  | 5 => (7, 2, [0, 1])
  | _ => (1, 0, [])

structure Wire where
  estimate : Option Nat
  candidate : Option Nat
  flag : Bool
  proposal : Nat

def faulty (c phase p q : Nat) : Wire :=
  if c = 1 ∧ phase = 0 then
    let report := if q = 1 ∨ q = 2 then some 0 else none
    ⟨report, report, decide (q = 1), q % 2⟩
  else if c = 2 then
    ⟨none, none, false, 2⟩
  else
    let k := (c + 2 * phase + 3 * p + q) % 5
    ⟨if k = 4 then none else some (k % 3),
     if k ≤ 1 then none else some ((k + 1) % 3),
     decide (k = 1 ∨ k = 3), if k = 4 then 2 else k % 2⟩

private def execution (n c mask : Nat) (bad : List Nat) : ByzantineEarly.Execution n Nat where
  input q := if mask.testBit q.val then 1 else 0
  good q := !(bad.contains q.val)
  fallback := 2
  ports phase := {
    firstWire := fun q p =>
      if c = 2 then none else some (faulty c phase p.val q.val).estimate
    secondWire := fun q p =>
      if c = 2 then none else some (faulty c phase p.val q.val).candidate
    thirdWire := fun q p =>
      if c = 2 then ⟨none, none⟩ else
        let report := faulty c phase p.val q.val
        ⟨some report.flag, if report.proposal = 2 then none else some report.proposal⟩
  }

private def trace (n c mask f : Nat) [NeZero n] (bad : List Nat) : IO Unit := do
  let e := execution n c mask bad
  let ids := List.finRange n
  for p in List.range 4 do
    let before := ByzantineEarly.run e f p
    let h := ByzantineEarly.phase e f p before
    let after := ByzantineEarly.run e f (p + 1)
    for q in ids do
      if e.good q then
        IO.println (Json.arr #[toJson c, toJson mask, toJson p, toJson q.val,
          toJson before[q].estimate, toJson (ids.map (h.firstRow q)), toJson (h.candidate q),
          toJson (ids.map (h.secondRow q)), toJson (h.vote q), toJson (h.proposal q),
          toJson (ids.map (h.flag q)), toJson (h.kingMessage q), toJson (h.flagCount q),
          toJson after[q].estimate, toJson (h.event q), toJson after[q].decision]).compress

def all : IO Unit := do
  for c in List.range 7 do
    let (n, f, bad) := params c
    if hn : n ≠ 0 then
      haveI : NeZero n := ⟨hn⟩
      for mask in ([0, 1, 8, 21, 42] : List Nat) do
        trace n c mask f bad

end ByzantineEarlyTrace

def main : IO Unit := ByzantineEarlyTrace.all
