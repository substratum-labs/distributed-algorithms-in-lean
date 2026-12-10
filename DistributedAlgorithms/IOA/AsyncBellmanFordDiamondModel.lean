import DistributedAlgorithms.IOA.AsyncBellmanFordModel
import Mathlib.Data.Fintype.Sum

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

open AsyncSpanningTree (Wiring)
open scoped NNReal

/-- The primary chain, one detour vertex per diamond, and an extra sink. -/
abbrev Vertex (depth : Nat) := Fin (depth+1) ⊕ (Fin depth ⊕ Unit)

/-- One direct link and two detour links per diamond, plus the sink link. -/
abbrev Link (depth : Nat) := Fin depth ⊕ (Fin depth ⊕ (Fin depth ⊕ Unit))

/-- Each unoriented link contributes a pair of opposite directed ports. -/
abbrev Edge (depth : Nat) := Link depth × Bool

def root (depth : Nat) : Vertex depth := .inl 0

def sink (depth : Nat) : Vertex depth := .inr (.inr ())

def parentsOfLink {depth : Nat} : Link depth → Vertex depth × Vertex depth
  | .inl i => (.inl i.castSucc,.inl i.succ)
  | .inr (.inl i) => (.inl i.castSucc,.inr (.inl i))
  | .inr (.inr (.inl i)) => (.inr (.inl i),.inl i.succ)
  | .inr (.inr (.inr ())) => (.inl (Fin.last depth),sink depth)

def wiring (depth : Nat) : Wiring (Vertex depth) (Edge depth) where
  source e := if e.2 then (parentsOfLink e.1).1 else (parentsOfLink e.1).2
  target e := if e.2 then (parentsOfLink e.1).2 else (parentsOfLink e.1).1
  reverse e := (e.1,!e.2)
  source_reverse e := by rcases e with ⟨link,flag⟩; cases flag <;> rfl
  target_reverse e := by rcases e with ⟨link,flag⟩; cases flag <;> rfl
  reverse_reverse e := by rcases e with ⟨link,flag⟩; cases flag <;> rfl

noncomputable def weights (depth : Nat) : Weights (wiring depth) where
  cost e := match e.1 with
    | .inl i => (2^(depth-1-i.val) : Nat)
    | .inr _ => 0
  reverse_cost _ := rfl

def direct {depth : Nat} (i : Fin depth) : Edge depth := (.inl i,true)
def enter {depth : Nat} (i : Fin depth) : Edge depth := (.inr (.inl i),true)
def exit {depth : Nat} (i : Fin depth) : Edge depth := (.inr (.inr (.inl i)),true)
def finalPort (depth : Nat) : Edge depth := (.inr (.inr (.inr ())),true)

theorem vertex_card (depth : Nat) : Fintype.card (Vertex depth) = 2*depth+2 := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

theorem direct_ends {depth : Nat} (i : Fin depth) :
    (wiring depth).source (direct i) = .inl i.castSucc ∧
    (wiring depth).target (direct i) = .inl i.succ := ⟨rfl,rfl⟩

theorem detour_ends {depth : Nat} (i : Fin depth) :
    (wiring depth).source (enter i) = .inl i.castSucc ∧
    (wiring depth).target (enter i) = .inr (.inl i) ∧
    (wiring depth).source (exit i) = .inr (.inl i) ∧
    (wiring depth).target (exit i) = .inl i.succ := ⟨rfl,rfl,rfl,rfl⟩

theorem final_port_ends (depth : Nat) :
    (wiring depth).source (finalPort depth) = .inl (Fin.last depth) ∧
    (wiring depth).target (finalPort depth) = sink depth := ⟨rfl,rfl⟩

end DistributedAlgorithms.AsyncBellmanFord.Diamond
