import Std
namespace DistributedAlgorithms.TwoRoundViews
inductive Party | a | b | c deriving DecidableEq, Repr
open Party
def others : Party → Party × Party
  | a => (b,c)
  | b => (a,c)
  | c => (a,b)
structure World where
  input : Party → Bool
  faulty : Party
  firstReport : Party → Bool
  secondReport : Party → Bool
def first (w : World) (sender receiver : Party) : Bool :=
  if sender=w.faulty then w.firstReport receiver else w.input sender
def second (w : World) (sender receiver third : Party) : Bool :=
  if sender=w.faulty then w.secondReport receiver else first w third sender
structure View where
  input : Bool
  direct₁ : Bool
  direct₂ : Bool
  indirect₁ : Bool
  indirect₂ : Bool
  deriving DecidableEq, Repr
def view (w : World) (p : Party) : View :=
  let (u,v) := others p
  ⟨w.input p,first w u p,first w v p,second w u p v,second w v p u⟩
def ones : World := ⟨fun p => p != c,c,fun _ => false,fun p => p != a⟩
def zeros : World := ⟨fun p => p==a,a,fun _ => true,fun p => p==c⟩
def splitWorld : World := ⟨fun p => p==a,b,fun p => p==a,fun p => p==c⟩
theorem indistinguishable_a : view ones a = view splitWorld a := by decide
theorem indistinguishable_c : view zeros c = view splitWorld c := by decide
/-- Impossibility for the fixed two-round reporting scheme and arbitrary final rules. -/
theorem no_decision_rules (rule : Party → View → Bool)
    (validity : ∀ w : World, ∀ val, (∀ p, p≠w.faulty → w.input p=val) →
      ∀ p, p≠w.faulty → rule p (view w p)=val)
    (agree : ∀ w : World, ∀ p q, p≠w.faulty → q≠w.faulty →
      rule p (view w p)=rule q (view w q)) : False := by
  have one := validity ones true (by intro p; cases p <;> decide) a (by decide)
  have zero := validity zeros false (by intro p; cases p <;> decide) c (by decide)
  rw [indistinguishable_a] at one
  rw [indistinguishable_c] at zero
  have same := agree splitWorld a c (by decide) (by decide)
  simp_all
end DistributedAlgorithms.TwoRoundViews
