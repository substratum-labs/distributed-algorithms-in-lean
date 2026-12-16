import Mathlib

/-!
# Chapter 20: Network Drinking Philosophers — Chandy–Misra (1984)

Standalone Lean 4 formalization of **Lynch (1996) §20.2.5**:
**Chandy & Misra (1984)** Drinking Philosophers with dynamic per-session bottle
subsets over an arbitrary finite undirected conflict graph `BottleGraph n`,
layered cleanly over the hygienic dining precedence mechanism.

## Formalized Results
1. `dp_bottle_conservation`: on every conflict edge `{u, v}`, both the bottle
   and the bottle-request token (as well as the underlying hygienic fork and
   fork-request token) are strictly conserved with total count `1`.
2. `dp_mutex_safety`: no two adjacent philosophers simultaneously drink while
   both needing their shared bottle.
3. `dp_concurrency_advantage`: explicit non-vacuous witness on the 4-node path
   graph `0 — 1 — 2 — 3` showing that two **adjacent** philosophers (`1` and `2`)
   needing disjoint bottle sets (`{0, 1}` vs. `{2, 3}`) **can** drink
   simultaneously in a reachable configuration (strictly more concurrent than
   Dining Philosophers).
4. `dp_liveness`: in every weakly fair execution `DPFairRun G`, every thirsty
   philosopher eventually enters `.drinking` (starvation-freedom).
-/

namespace DistributedAlgorithms.NetworkResourceAllocation.NetworkDrinking

/-- Undirected conflict/bottle graph on `Fin n`. -/
structure BottleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

/-- Local drinking status of a philosopher. -/
inductive DrinkStatus where
  | tranquil
  | thirsty
  | drinking
  deriving DecidableEq, Repr

/-- Local status of the underlying hygienic dining layer. -/
inductive DineStatus where
  | thinking
  | hungry
  | eating
  deriving DecidableEq, Repr

/-- Messages on the underlying hygienic dining FIFO channels. -/
inductive ForkMsg where
  | fork
  | forkReq
  deriving DecidableEq, Repr

/-- Messages on the drinking-layer bottle FIFO channels. -/
inductive BottleMsg where
  | bottle
  | bottleReq
  deriving DecidableEq, Repr

/-- Global configuration of Chandy–Misra (1984) Drinking Philosophers. -/
structure DPConfig (n : Nat) where
  -- Drinking layer
  drinkStatus : Fin n → DrinkStatus
  needed : Fin n → Fin n → Bool
  holdsBottle : Fin n → Fin n → Bool
  holdsBottleReq : Fin n → Fin n → Bool
  bottleChan : Fin n → Fin n → List BottleMsg
  -- Underlying hygienic dining layer
  dineStatus : Fin n → DineStatus
  holdsFork : Fin n → Fin n → Bool
  forkClean : Fin n → Fin n → Bool
  holdsForkReq : Fin n → Fin n → Bool
  forkChan : Fin n → Fin n → List ForkMsg

/-- Initial configuration: all philosophers `.tranquil` and `.thinking`, no
    bottles needed; for every edge `{u, v}` with `u.1 < v.1`, `v` holds the
    bottle and dirty fork while `u` holds both request tokens; all channels empty. -/
def dpInit {n : Nat} (G : BottleGraph n) : DPConfig n where
  drinkStatus _ := .tranquil
  needed _ _ := false
  holdsBottle u v := G.adj u v && decide (v.1 < u.1)
  holdsBottleReq u v := G.adj u v && decide (u.1 < v.1)
  bottleChan _ _ := []
  dineStatus _ := .thinking
  holdsFork u v := G.adj u v && decide (v.1 < u.1)
  forkClean _ _ := false
  holdsForkReq u v := G.adj u v && decide (u.1 < v.1)
  forkChan _ _ := []

/-- Actions of the Chandy–Misra Drinking Philosophers protocol. -/
inductive DPAction (n : Nat) where
  -- Drinking layer actions
  | enterThirsty (u : Fin n) (need : Fin n → Bool)
  | sendBottleReq (u v : Fin n)
  | sendBottle (u v : Fin n)
  | recvBottle (u v : Fin n)
  | recvBottleReq (u v : Fin n)
  | enterDrinking (u : Fin n)
  | exitDrinking (u : Fin n)
  -- Underlying hygienic dining layer actions
  | enterHungry (u : Fin n)
  | sendForkReq (u v : Fin n)
  | sendFork (u v : Fin n)
  | recvFork (u v : Fin n)
  | recvForkReq (u v : Fin n)
  | enterEating (u : Fin n)
  | exitEating (u : Fin n)

/-- Count occurrences of a fork message in a channel. -/
def countFork (m : ForkMsg) (l : List ForkMsg) : Nat := l.count m

/-- Count occurrences of a bottle message in a channel. -/
def countBottle (m : BottleMsg) (l : List BottleMsg) : Nat := l.count m

/-- Hygienic dining precedence `u ≺ v` in the underlying fork layer. -/
def dpPrec {n : Nat} (G : BottleGraph n) (s : DPConfig n) (u v : Fin n) : Prop :=
  G.adj u v = true ∧
  ((s.holdsFork u v = true ∧ (s.dineStatus u = .eating ∨ s.forkClean u v = true)) ∨
   countFork .fork (s.forkChan v u) > 0 ∨
   (s.holdsFork v u = true ∧ s.forkClean v u = false ∧ s.dineStatus v ≠ .eating))

/-- Single-step transition relation of Chandy–Misra (1984) Drinking Philosophers. -/
inductive DPStep {n : Nat} (G : BottleGraph n) :
    DPConfig n → DPAction n → DPConfig n → Prop where
  | enterThirsty (s : DPConfig n) (u : Fin n) (need : Fin n → Bool)
      (hTran : s.drinkStatus u = .tranquil)
      (hDineTh : s.dineStatus u = .thinking)
      (hNeedValid : ∀ v : Fin n, need v = true → G.adj u v = true) :
      DPStep G s (.enterThirsty u need)
        { s with
          drinkStatus := Function.update s.drinkStatus u .thirsty
          needed := Function.update s.needed u need }
  | sendBottleReq (s : DPConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hThirsty : s.drinkStatus u = .thirsty)
      (hNeed : s.needed u v = true)
      (hNoB : s.holdsBottle u v = false)
      (hBReq : s.holdsBottleReq u v = true) :
      DPStep G s (.sendBottleReq u v)
        { s with
          holdsBottleReq := fun a b => if a = u ∧ b = v then false else s.holdsBottleReq a b
          bottleChan := fun a b => if a = u ∧ b = v then s.bottleChan a b ++ [.bottleReq] else s.bottleChan a b }
  | sendBottle (s : DPConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hB : s.holdsBottle u v = true)
      (hBReq : s.holdsBottleReq u v = true)
      (hYield : s.needed u v = false ∨ (s.drinkStatus u ≠ .drinking ∧ ¬ dpPrec G s u v)) :
      DPStep G s (.sendBottle u v)
        { s with
          holdsBottle := fun a b => if a = u ∧ b = v then false else s.holdsBottle a b
          bottleChan := fun a b => if a = u ∧ b = v then s.bottleChan a b ++ [.bottle] else s.bottleChan a b }
  | recvBottle (s : DPConfig n) (u v : Fin n) (rest : List BottleMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.bottleChan u v = .bottle :: rest) :
      DPStep G s (.recvBottle u v)
        { s with
          holdsBottle := fun a b => if a = v ∧ b = u then true else s.holdsBottle a b
          bottleChan := fun a b => if a = u ∧ b = v then rest else s.bottleChan a b }
  | recvBottleReq (s : DPConfig n) (u v : Fin n) (rest : List BottleMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.bottleChan u v = .bottleReq :: rest) :
      DPStep G s (.recvBottleReq u v)
        { s with
          holdsBottleReq := fun a b => if a = v ∧ b = u then true else s.holdsBottleReq a b
          bottleChan := fun a b => if a = u ∧ b = v then rest else s.bottleChan a b }
  | enterDrinking (s : DPConfig n) (u : Fin n)
      (hThirsty : s.drinkStatus u = .thirsty)
      (hAllB : ∀ v : Fin n, s.needed u v = true →
        s.holdsBottle u v = true ∧ ¬ (s.holdsBottleReq u v = true ∧ ¬ dpPrec G s u v)) :
      DPStep G s (.enterDrinking u)
        { s with drinkStatus := Function.update s.drinkStatus u .drinking }
  | exitDrinking (s : DPConfig n) (u : Fin n) (hDrink : s.drinkStatus u = .drinking) :
      DPStep G s (.exitDrinking u)
        { s with
          drinkStatus := Function.update s.drinkStatus u .tranquil
          needed := Function.update s.needed u (fun _ => false) }
  -- Underlying hygienic dining layer transitions
  | enterHungry (s : DPConfig n) (u : Fin n)
      (hTh : s.dineStatus u = .thinking) (hThirsty : s.drinkStatus u = .thirsty) :
      DPStep G s (.enterHungry u)
        { s with dineStatus := Function.update s.dineStatus u .hungry }
  | sendForkReq (s : DPConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hHung : s.dineStatus u = .hungry)
      (hNoF : s.holdsFork u v = false)
      (hReq : s.holdsForkReq u v = true) :
      DPStep G s (.sendForkReq u v)
        { s with
          holdsForkReq := fun a b => if a = u ∧ b = v then false else s.holdsForkReq a b
          forkChan := fun a b => if a = u ∧ b = v then s.forkChan a b ++ [.forkReq] else s.forkChan a b }
  | sendFork (s : DPConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hNotEat : s.dineStatus u ≠ .eating)
      (hF : s.holdsFork u v = true)
      (hDirty : s.forkClean u v = false)
      (hReq : s.holdsForkReq u v = true) :
      DPStep G s (.sendFork u v)
        { s with
          holdsFork := fun a b => if a = u ∧ b = v then false else s.holdsFork a b
          forkChan := fun a b => if a = u ∧ b = v then s.forkChan a b ++ [.fork] else s.forkChan a b }
  | recvFork (s : DPConfig n) (u v : Fin n) (rest : List ForkMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.forkChan u v = .fork :: rest) :
      DPStep G s (.recvFork u v)
        { s with
          holdsFork := fun a b => if a = v ∧ b = u then true else s.holdsFork a b
          forkClean := fun a b => if a = v ∧ b = u then true else s.forkClean a b
          forkChan := fun a b => if a = u ∧ b = v then rest else s.forkChan a b }
  | recvForkReq (s : DPConfig n) (u v : Fin n) (rest : List ForkMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.forkChan u v = .forkReq :: rest) :
      DPStep G s (.recvForkReq u v)
        { s with
          holdsForkReq := fun a b => if a = v ∧ b = u then true else s.holdsForkReq a b
          forkChan := fun a b => if a = u ∧ b = v then rest else s.forkChan a b }
  | enterEating (s : DPConfig n) (u : Fin n)
      (hHung : s.dineStatus u = .hungry)
      (hAllF : ∀ v : Fin n, G.adj u v = true →
        s.holdsFork u v = true ∧ ¬ (s.forkClean u v = false ∧ s.holdsForkReq u v = true)) :
      DPStep G s (.enterEating u)
        { s with dineStatus := Function.update s.dineStatus u .eating }
  | exitEating (s : DPConfig n) (u : Fin n)
      (hEat : s.dineStatus u = .eating)
      (hNotThirsty : s.drinkStatus u ≠ .thirsty) :
      DPStep G s (.exitEating u)
        { s with
          dineStatus := Function.update s.dineStatus u .thinking
          forkClean := fun a b => if a = u then false else s.forkClean a b }

/-- Reachability from `dpInit G`. -/
def DPReach {n : Nat} (G : BottleGraph n) (s : DPConfig n) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, DPStep G s1 a s2) (dpInit G) s

private lemma badj_ne {n : Nat} (G : BottleGraph n) {u v : Fin n} (h : G.adj u v = true) :
    u ≠ v := by
  intro hEq; subst hEq; rw [G.irrefl] at h; cases h

private lemma cf_nil (m : ForkMsg) : countFork m [] = 0 := rfl
private lemma cf_cons_self (m : ForkMsg) (l : List ForkMsg) : countFork m (m :: l) = countFork m l + 1 := by
  simp [countFork]
private lemma cf_cons_ne {m m' : ForkMsg} (h : m ≠ m') (l : List ForkMsg) : countFork m (m' :: l) = countFork m l := by
  simp [countFork, Ne.symm h]
private lemma cf_app_self (m : ForkMsg) (l : List ForkMsg) : countFork m (l ++ [m]) = countFork m l + 1 := by
  simp [countFork, List.count_append]
private lemma cf_app_ne {m m' : ForkMsg} (h : m ≠ m') (l : List ForkMsg) : countFork m (l ++ [m']) = countFork m l := by
  simp [countFork, List.count_append, Ne.symm h]

private lemma cb_nil (m : BottleMsg) : countBottle m [] = 0 := rfl
private lemma cb_cons_self (m : BottleMsg) (l : List BottleMsg) : countBottle m (m :: l) = countBottle m l + 1 := by
  simp [countBottle]
private lemma cb_cons_ne {m m' : BottleMsg} (h : m ≠ m') (l : List BottleMsg) : countBottle m (m' :: l) = countBottle m l := by
  simp [countBottle, Ne.symm h]
private lemma cb_app_self (m : BottleMsg) (l : List BottleMsg) : countBottle m (l ++ [m]) = countBottle m l + 1 := by
  simp [countBottle, List.count_append]
private lemma cb_app_ne {m m' : BottleMsg} (h : m ≠ m') (l : List BottleMsg) : countBottle m (l ++ [m']) = countBottle m l := by
  simp [countBottle, List.count_append, Ne.symm h]

private lemma dp_transGen_mono {α : Type*} {R1 R2 : α → α → Prop}
    (hImp : ∀ a b, R1 a b → R2 a b) {x y : α} (h : Relation.TransGen R1 x y) :
    Relation.TransGen R2 x y := by
  induction h with
  | single hab => exact Relation.TransGen.single (hImp _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hImp _ _ hbc)

private lemma dp_acyclic_source {α : Type*} {R R' : α → α → Prop} {u : α}
    (hAcyc : ∀ x, ¬ Relation.TransGen R x x)
    (hNoIn : ∀ x, ¬ R' x u)
    (hOther : ∀ x y, x ≠ u → y ≠ u → R' x y → R x y) :
    ∀ x, ¬ Relation.TransGen R' x x := by
  have hAvoid : ∀ x y, Relation.TransGen R' x y → y ≠ u → (x = u → False) → Relation.TransGen R x y := by
    intro x y hP
    induction hP with
    | single hXY => intro hy hx; exact Relation.TransGen.single (hOther _ _ hx hy hXY)
    | @tail b c hP' hBC ih =>
      intro hc hx
      have hbNe : b ≠ u := by
        intro hEq; subst hEq
        cases hP' with
        | single h => exact hNoIn _ h
        | tail _ h => exact hNoIn _ h
      exact Relation.TransGen.tail (ih hbNe hx) (hOther b c hbNe hc hBC)
  intro x hCycle
  have hxNe : x ≠ u := by
    intro hEq; subst hEq
    cases hCycle with
    | single h => exact hNoIn _ h
    | tail _ h => exact hNoIn _ h
  exact hAcyc x (hAvoid x x hCycle hxNe hxNe)

private lemma dp_acyclic_sink {α : Type*} {R R' : α → α → Prop} {u : α}
    (hAcyc : ∀ x, ¬ Relation.TransGen R x x)
    (hNoOut : ∀ y, ¬ R' u y)
    (hOther : ∀ x y, x ≠ u → y ≠ u → R' x y → R x y) :
    ∀ x, ¬ Relation.TransGen R' x x := by
  have hAvoid : ∀ x y, Relation.TransGen R' x y → x ≠ u → y ≠ u → Relation.TransGen R x y := by
    intro x y hP
    induction hP with
    | single hXY => intro hx hy; exact Relation.TransGen.single (hOther _ _ hx hy hXY)
    | @tail b c _ hBC ih =>
      intro hx hc
      have hbNe : b ≠ u := fun hEq => hNoOut c (hEq ▸ hBC)
      exact Relation.TransGen.tail (ih hx hbNe) (hOther b c hbNe hc hBC)
  intro x hCycle
  have hxNe : x ≠ u := by
    intro hEq; subst hEq
    cases hCycle using Relation.TransGen.head_induction_on with
    | single h => exact hNoOut _ h
    | head h _ => exact hNoOut _ h
  exact hAcyc x (hAvoid x x hCycle hxNe hxNe)

/-- Full inductive invariant of Chandy–Misra (1984) Drinking Philosophers. -/
structure DPInv {n : Nat} (G : BottleGraph n) (s : DPConfig n) : Prop where
  -- Bottle layer invariants
  bottle_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsBottle u v then 1 else 0) + (if s.holdsBottle v u then 1 else 0) +
    countBottle .bottle (s.bottleChan u v) + countBottle .bottle (s.bottleChan v u) = 1
  breq_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsBottleReq u v then 1 else 0) + (if s.holdsBottleReq v u then 1 else 0) +
    countBottle .bottleReq (s.bottleChan u v) + countBottle .bottleReq (s.bottleChan v u) = 1
  bchan_shape : ∀ u v : Fin n, G.adj u v = true →
    s.bottleChan u v = [] ∨ s.bottleChan u v = [.bottle] ∨
    s.bottleChan u v = [.bottleReq] ∨ s.bottleChan u v = [.bottle, .bottleReq]
  drinking_holds : ∀ u : Fin n, s.drinkStatus u = .drinking →
    ∀ v : Fin n, s.needed u v = true → s.holdsBottle u v = true
  needed_valid : ∀ u v : Fin n, s.needed u v = true → G.adj u v = true
  -- Underlying hygienic dining layer invariants
  fork_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsFork u v then 1 else 0) + (if s.holdsFork v u then 1 else 0) +
    countFork .fork (s.forkChan u v) + countFork .fork (s.forkChan v u) = 1
  freq_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsForkReq u v then 1 else 0) + (if s.holdsForkReq v u then 1 else 0) +
    countFork .forkReq (s.forkChan u v) + countFork .forkReq (s.forkChan v u) = 1
  fchan_shape : ∀ u v : Fin n, G.adj u v = true →
    s.forkChan u v = [] ∨ s.forkChan u v = [.fork] ∨
    s.forkChan u v = [.forkReq] ∨ s.forkChan u v = [.fork, .forkReq]
  eating_holds : ∀ u : Fin n, s.dineStatus u = .eating →
    ∀ v : Fin n, G.adj u v = true → s.holdsFork u v = true
  clean_not_thinking : ∀ u v : Fin n, G.adj u v = true →
    ((s.holdsFork u v = true ∧ s.forkClean u v = true) ∨ countFork .fork (s.forkChan v u) > 0) →
    s.dineStatus u ≠ .thinking
  freq_not_behind_fork : ∀ u v : Fin n, G.adj u v = true →
    (s.holdsForkReq u v = true ∨ countFork .forkReq (s.forkChan u v) > 0) →
    countFork .fork (s.forkChan v u) = 0
  freq_chan_no_fork : ∀ u v : Fin n, G.adj u v = true →
    countFork .forkReq (s.forkChan u v) > 0 → s.holdsFork u v = false
  freq_active_not_thinking : ∀ u v : Fin n, G.adj u v = true →
    (countFork .forkReq (s.forkChan u v) > 0 ∨ (s.holdsForkReq v u = true ∧ s.holdsFork v u = true)) →
    s.dineStatus u ≠ .thinking
  prec_acyclic : ∀ u : Fin n, ¬ Relation.TransGen (dpPrec G s) u u

private lemma dpPrec_total {n : Nat} {G : BottleGraph n} {s : DPConfig n}
    (hInv : DPInv G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    dpPrec G s u v ∨ dpPrec G s v u := by
  have hSum := hInv.fork_sum u v hAdj
  by_cases hFu : s.holdsFork u v = true
  · by_cases hEC : s.dineStatus u = .eating ∨ s.forkClean u v = true
    · exact Or.inl ⟨hAdj, Or.inl ⟨hFu, hEC⟩⟩
    · push Not at hEC
      exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inr (Or.inr ⟨hFu, Bool.eq_false_iff.mpr hEC.2, hEC.1⟩)⟩
  · by_cases hFv : s.holdsFork v u = true
    · by_cases hEC : s.dineStatus v = .eating ∨ s.forkClean v u = true
      · exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inl ⟨hFv, hEC⟩⟩
      · push Not at hEC
        exact Or.inl ⟨hAdj, Or.inr (Or.inr ⟨hFv, Bool.eq_false_iff.mpr hEC.2, hEC.1⟩)⟩
    · have hW : countFork .fork (s.forkChan u v) > 0 ∨ countFork .fork (s.forkChan v u) > 0 := by
        simp [hFu, hFv] at hSum; omega
      rcases hW with hWuv | hWvu
      · exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inr (Or.inl hWuv)⟩
      · exact Or.inl ⟨hAdj, Or.inr (Or.inl hWvu)⟩

private lemma dpInv_init {n : Nat} (G : BottleGraph n) : DPInv G (dpInit G) where
  bottle_sum u v hAdj := by
    have hne := badj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [dpInit, hAdj, hAdj', Bool.true_and, cb_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  breq_sum u v hAdj := by
    have hne := badj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [dpInit, hAdj, hAdj', Bool.true_and, cb_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  bchan_shape _ _ _ := Or.inl rfl
  drinking_holds _ h := by simp [dpInit] at h
  needed_valid _ _ h := by simp [dpInit] at h
  fork_sum u v hAdj := by
    have hne := badj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [dpInit, hAdj, hAdj', Bool.true_and, cf_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  freq_sum u v hAdj := by
    have hne := badj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [dpInit, hAdj, hAdj', Bool.true_and, cf_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  fchan_shape _ _ _ := Or.inl rfl
  eating_holds _ h := by simp [dpInit] at h
  clean_not_thinking _ _ _ h := by simp [dpInit, cf_nil] at h
  freq_not_behind_fork _ _ _ _ := rfl
  freq_chan_no_fork _ _ _ h := by simp [dpInit, cf_nil] at h
  freq_active_not_thinking _ _ _ h := by simp [dpInit, cf_nil] at h; omega
  prec_acyclic u hCycle := by
    have hInc : ∀ a b : Fin n, Relation.TransGen (dpPrec G (dpInit G)) a b → a.1 < b.1 := by
      intro a b hP
      induction hP with
      | single hAB =>
        rcases hAB.2 with ⟨_, hC⟩ | hW | ⟨hFv, _, _⟩
        · simp [dpInit] at hC
        · simp [dpInit, cf_nil] at hW
        · simp [dpInit] at hFv; exact hFv.2
      | tail _ hBC ih =>
        rcases hBC.2 with ⟨_, hC⟩ | hW | ⟨hFv, _, _⟩
        · simp [dpInit] at hC
        · simp [dpInit, cf_nil] at hW
        · simp [dpInit] at hFv; exact lt_trans ih hFv.2
    exact Nat.lt_irrefl u.1 (hInc u u hCycle)

private lemma dpInv_step {n : Nat} {G : BottleGraph n} {s s' : DPConfig n} {a : DPAction n}
    (hInv : DPInv G s) (hStep : DPStep G s a s') : DPInv G s' := by
  cases hStep with
  | enterThirsty u need _ _ hNeedValid =>
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, ?_, ?_,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x hD v hN; dsimp only at hD hN
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hD
      · rw [Function.update_of_ne hx] at hD hN; exact hInv.drinking_holds x hD v hN
    · intro x v hN; dsimp only at hN
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hN; exact hNeedValid v hN
      · rw [Function.update_of_ne hx] at hN; exact hInv.needed_valid x v hN
  | sendBottleReq u v hAdj _ _ _ hBReq =>
    have hne := badj_ne G hAdj
    have hBSum := hInv.breq_sum u v hAdj
    have hNoInChan : countBottle .bottleReq (s.bottleChan u v) = 0 := by simp [hBReq] at hBSum; omega
    refine ⟨?_, ?_, ?_, hInv.drinking_holds, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x y hA; dsimp only
      have hS := hInv.bottle_sum x y hA
      have hC1 : countBottle .bottle (if x = u ∧ y = v then s.bottleChan x y ++ [.bottleReq] else s.bottleChan x y) =
          countBottle .bottle (s.bottleChan x y) := by
        split_ifs
        · exact cb_app_ne (by decide) _
        · rfl
      have hC2 : countBottle .bottle (if y = u ∧ x = v then s.bottleChan y x ++ [.bottleReq] else s.bottleChan y x) =
          countBottle .bottle (s.bottleChan y x) := by
        split_ifs
        · exact cb_app_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.breq_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hBReq, cb_app_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1, hBReq, cb_app_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.bchan_shape x y hA with h0 | h1' | h2' | h3'
        · right; right; left; simp [h0]
        · right; right; right; simp [h1']
        · rw [h2'] at hNoInChan; simp [countBottle] at hNoInChan
        · rw [h3'] at hNoInChan; simp [countBottle] at hNoInChan
      · simp only [h1, ite_false]; exact hInv.bchan_shape x y hA
  | sendBottle u v hAdj hB hBReq hYield =>
    have hne := badj_ne G hAdj
    have hBSum := hInv.bottle_sum u v hAdj
    have hRSum := hInv.breq_sum u v hAdj
    have hNoBChan : countBottle .bottle (s.bottleChan u v) = 0 := by simp [hB] at hBSum; omega
    have hNoRChan : countBottle .bottleReq (s.bottleChan u v) = 0 := by simp [hBReq] at hRSum; omega
    have hEmpty : s.bottleChan u v = [] := by
      rcases hInv.bchan_shape u v hAdj with h0 | h1 | h2 | h3
      · exact h0
      · rw [h1] at hNoBChan; simp [countBottle] at hNoBChan
      · rw [h2] at hNoRChan; simp [countBottle] at hNoRChan
      · rw [h3] at hNoBChan; simp [countBottle] at hNoBChan
    refine ⟨?_, ?_, ?_, ?_, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x y hA; dsimp only
      have hS := hInv.bottle_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hB, cb_app_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1, hB, cb_app_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      have hS := hInv.breq_sum x y hA
      have hC1 : countBottle .bottleReq (if x = u ∧ y = v then s.bottleChan x y ++ [.bottle] else s.bottleChan x y) =
          countBottle .bottleReq (s.bottleChan x y) := by
        split_ifs
        · exact cb_app_ne (by decide) _
        · rfl
      have hC2 : countBottle .bottleReq (if y = u ∧ x = v then s.bottleChan y x ++ [.bottle] else s.bottleChan y x) =
          countBottle .bottleReq (s.bottleChan y x) := by
        split_ifs
        · exact cb_app_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; right; left; simp [hEmpty]
      · simp only [h1, ite_false]; exact hInv.bchan_shape x y hA
    · intro x hD y hN; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        rcases hYield with hNoNeed | ⟨hNotD, _⟩
        · rw [hNoNeed] at hN; cases hN
        · exact absurd hD hNotD
      · simp [h1, hInv.drinking_holds x hD y hN]
  | recvBottle u v rest hAdj hChan =>
    have hne := badj_ne G hAdj
    have hBSum := hInv.bottle_sum u v hAdj
    rw [hChan, cb_cons_self] at hBSum
    have hNoBu : s.holdsBottle u v = false := by cases h : s.holdsBottle u v <;> simp [h] at hBSum ⊢; omega
    have hNoBv : s.holdsBottle v u = false := by cases h : s.holdsBottle v u <;> simp [h] at hBSum ⊢; omega
    refine ⟨?_, ?_, ?_, ?_, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x y hA; dsimp only
      have hS := hInv.bottle_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoBu, hNoBv, hChan, cb_cons_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoBu, hNoBv, hChan, cb_cons_self] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      have hS := hInv.breq_sum x y hA
      have hC1 : countBottle .bottleReq (if x = u ∧ y = v then rest else s.bottleChan x y) =
          countBottle .bottleReq (s.bottleChan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cb_cons_ne (by decide)]
        · rfl
      have hC2 : countBottle .bottleReq (if y = u ∧ x = v then rest else s.bottleChan y x) =
          countBottle .bottleReq (s.bottleChan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cb_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.bchan_shape x y hA with h0 | h1' | h2' | h3'
        · rw [h0] at hChan; cases hChan
        · rw [h1'] at hChan; cases hChan; exact Or.inl rfl
        · rw [h2'] at hChan; cases hChan
        · rw [h3'] at hChan; cases hChan; exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [h1, ite_false]; exact hInv.bchan_shape x y hA
    · intro x hD y hN; dsimp only
      by_cases h1 : x = v ∧ y = u
      · simp [h1]
      · simp [h1, hInv.drinking_holds x hD y hN]
  | recvBottleReq u v rest hAdj hChan =>
    have hne := badj_ne G hAdj
    have hRestNil : rest = [] := by
      rcases hInv.bchan_shape u v hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hChan; cases hChan
      · rw [h1] at hChan; cases hChan
      · rw [h2] at hChan; cases hChan; rfl
      · rw [h3] at hChan; cases hChan
    subst hRestNil
    have hRSum := hInv.breq_sum u v hAdj
    rw [hChan, cb_cons_self, cb_nil] at hRSum
    have hNoRv : s.holdsBottleReq v u = false := by cases h : s.holdsBottleReq v u <;> simp [h] at hRSum ⊢; omega
    refine ⟨?_, ?_, ?_, hInv.drinking_holds, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x y hA; dsimp only
      have hS := hInv.bottle_sum x y hA
      have hC1 : countBottle .bottle (if x = u ∧ y = v then [] else s.bottleChan x y) =
          countBottle .bottle (s.bottleChan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cb_cons_ne (by decide)]
        · rfl
      have hC2 : countBottle .bottle (if y = u ∧ x = v then [] else s.bottleChan y x) =
          countBottle .bottle (s.bottleChan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cb_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.breq_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoRv, hChan, cb_cons_self, cb_nil] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoRv, hChan, cb_cons_self, cb_nil] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · simp [h1]
      · simp only [h1, ite_false]; exact hInv.bchan_shape x y hA
  | enterDrinking u _ hAllB =>
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, ?_, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    intro x hD v hN; dsimp only at hD
    by_cases hx : x = u
    · subst hx; exact (hAllB v hN).1
    · rw [Function.update_of_ne hx] at hD; exact hInv.drinking_holds x hD v hN
  | exitDrinking u _ =>
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, ?_, ?_,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, hInv.eating_holds,
      hInv.clean_not_thinking, hInv.freq_not_behind_fork, hInv.freq_chan_no_fork,
      hInv.freq_active_not_thinking, hInv.prec_acyclic⟩
    · intro x hD v hN; dsimp only at hD hN
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hD
      · rw [Function.update_of_ne hx] at hD hN; exact hInv.drinking_holds x hD v hN
    · intro x v hN; dsimp only at hN
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hN
      · rw [Function.update_of_ne hx] at hN; exact hInv.needed_valid x v hN
  -- Underlying hygienic dining layer steps
  | enterHungry u hTh _ =>
    have hPrecEq : ∀ x y, dpPrec G { s with dineStatus := Function.update s.dineStatus u .hungry } x y ↔
        dpPrec G s x y := by
      intro x y; unfold dpPrec; dsimp only
      have hx : (Function.update s.dineStatus u .hungry x = .eating) ↔ (s.dineStatus x = .eating) := by
        by_cases h : x = u
        · subst h; simp [Function.update, hTh]
        · rw [Function.update_of_ne h]
      have hy : (Function.update s.dineStatus u .hungry y ≠ .eating) ↔ (s.dineStatus y ≠ .eating) := by
        by_cases h : y = u
        · subst h; simp [Function.update, hTh]
        · rw [Function.update_of_ne h]
      simp only [hx, hy]
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, ?_, ?_, hInv.freq_not_behind_fork,
      hInv.freq_chan_no_fork, ?_, ?_⟩
    · intro x hE v hA; dsimp only at hE
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hE
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hA
    · intro x v hA hC; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hA hC
    · intro x v hA hR; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.freq_active_not_thinking x v hA hR
    · intro x hCyc
      exact hInv.prec_acyclic x (dp_transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | sendForkReq u v hAdj hHung hNoF hReq =>
    have hne := badj_ne G hAdj
    have hReqSumUV := hInv.freq_sum u v hAdj
    have hNoInChan : countFork .forkReq (s.forkChan u v) = 0 := by simp [hReq] at hReqSumUV; omega
    have hPrecEq : ∀ x y, dpPrec G
        { s with
          holdsForkReq := fun a b => if a = u ∧ b = v then false else s.holdsForkReq a b
          forkChan := fun a b => if a = u ∧ b = v then s.forkChan a b ++ [.forkReq] else s.forkChan a b } x y ↔
        dpPrec G s x y := by
      intro x y; unfold dpPrec; dsimp only
      by_cases h : y = u ∧ x = v
      · rcases h with ⟨rfl, rfl⟩; simp [cf_app_ne (show ForkMsg.fork ≠ ForkMsg.forkReq by decide)]
      · simp [h]
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      ?_, ?_, ?_, hInv.eating_holds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      have hC1 : countFork .fork (if x = u ∧ y = v then s.forkChan x y ++ [.forkReq] else s.forkChan x y) =
          countFork .fork (s.forkChan x y) := by
        split_ifs
        · exact cf_app_ne (by decide) _
        · rfl
      have hC2 : countFork .fork (if y = u ∧ x = v then s.forkChan y x ++ [.forkReq] else s.forkChan y x) =
          countFork .fork (s.forkChan y x) := by
        split_ifs
        · exact cf_app_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.freq_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hReq, cf_app_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩; simp [h1, hReq, cf_app_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.fchan_shape x y hA with h0 | h1' | h2' | h3'
        · right; right; left; simp [h0]
        · right; right; right; simp [h1']
        · rw [h2'] at hNoInChan; simp [countFork] at hNoInChan
        · rw [h3'] at hNoInChan; simp [countFork] at hNoInChan
      · simp only [h1, ite_false]; exact hInv.fchan_shape x y hA
    · intro x y hA hC; dsimp only at hC
      have hC' : (s.holdsFork x y = true ∧ s.forkClean x y = true) ∨ countFork .fork (s.forkChan y x) > 0 := by
        rcases hC with h1 | h2
        · exact Or.inl h1
        · by_cases h : y = u ∧ x = v
          · rcases h with ⟨rfl, rfl⟩
            simp [cf_app_ne (show ForkMsg.fork ≠ ForkMsg.forkReq by decide)] at h2; exact Or.inr h2
          · simp [h] at h2; exact Or.inr h2
      exact hInv.clean_not_thinking x y hA hC'
    · intro x y hA hR; dsimp only at hR ⊢
      have hW : countFork .fork (if y = u ∧ x = v then s.forkChan y x ++ [.forkReq] else s.forkChan y x) =
          countFork .fork (s.forkChan y x) := by
        split_ifs
        · exact cf_app_ne (by decide) _
        · rfl
      rw [hW]
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact hInv.freq_not_behind_fork x y hA (Or.inl hReq)
      · rcases hR with hR1 | hR2
        · simp [h1] at hR1; exact hInv.freq_not_behind_fork x y hA (Or.inl hR1)
        · simp [h1] at hR2; exact hInv.freq_not_behind_fork x y hA (Or.inr hR2)
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact hNoF
      · simp [h1] at hR; exact hInv.freq_chan_no_fork x y hA hR
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [hHung]
      · rcases hR with hR1 | ⟨hR2, hR3⟩
        · simp [h1] at hR1; exact hInv.freq_active_not_thinking x y hA (Or.inl hR1)
        · by_cases h2 : y = u ∧ x = v
          · rcases h2 with ⟨rfl, rfl⟩; simp at hR2
          · simp [h2] at hR2; exact hInv.freq_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (dp_transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | sendFork u v hAdj hNotEat hF hDirty hReq =>
    have hne := badj_ne G hAdj
    have hFSum := hInv.fork_sum u v hAdj
    have hRSum := hInv.freq_sum u v hAdj
    have hNoFChan : countFork .fork (s.forkChan u v) = 0 := by simp [hF] at hFSum; omega
    have hNoRChan : countFork .forkReq (s.forkChan u v) = 0 := by simp [hReq] at hRSum; omega
    have hEmpty : s.forkChan u v = [] := by
      rcases hInv.fchan_shape u v hAdj with h0 | h1 | h2 | h3
      · exact h0
      · rw [h1] at hNoFChan; simp [countFork] at hNoFChan
      · rw [h2] at hNoRChan; simp [countFork] at hNoRChan
      · rw [h3] at hNoFChan; simp [countFork] at hNoFChan
    have hNoReqVU : s.holdsForkReq v u = false ∧ countFork .forkReq (s.forkChan v u) = 0 := by
      simp [hReq] at hRSum
      exact ⟨by cases h : s.holdsForkReq v u <;> simp [h] at hRSum ⊢; omega, by omega⟩
    have hNoForkVU : s.holdsFork v u = false ∧ countFork .fork (s.forkChan v u) = 0 := by
      simp [hF] at hFSum
      exact ⟨by cases h : s.holdsFork v u <;> simp [h] at hFSum ⊢; omega, by omega⟩
    have hPrecImp : ∀ x y, dpPrec G
        { s with
          holdsFork := fun a b => if a = u ∧ b = v then false else s.holdsFork a b
          forkChan := fun a b => if a = u ∧ b = v then s.forkChan a b ++ [.fork] else s.forkChan a b } x y →
        dpPrec G s x y := by
      intro x y hP; unfold dpPrec at hP ⊢; dsimp only at hP ⊢
      refine ⟨hP.1, ?_⟩
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        rcases hP.2 with ⟨hF', _⟩ | hW' | ⟨hFv, _, _⟩
        · simp at hF'
        · simp [hNot2, hNoForkVU.2] at hW'
        · simp [hNot2, hNoForkVU.1] at hFv
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨hF, hDirty, hNotEat⟩)
        · rcases hP.2 with ⟨hF', hC'⟩ | hW' | ⟨hFv, hDv, hNEv⟩
          · simp [h1] at hF'; exact Or.inl ⟨hF', hC'⟩
          · simp [h2] at hW'; exact Or.inr (Or.inl hW')
          · simp [h2] at hFv; exact Or.inr (Or.inr ⟨hFv, hDv, hNEv⟩)
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hF, cf_app_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩; simp [h1, hF, cf_app_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      have hS := hInv.freq_sum x y hA
      have hC1 : countFork .forkReq (if x = u ∧ y = v then s.forkChan x y ++ [.fork] else s.forkChan x y) =
          countFork .forkReq (s.forkChan x y) := by
        split_ifs
        · exact cf_app_ne (by decide) _
        · rfl
      have hC2 : countFork .forkReq (if y = u ∧ x = v then s.forkChan y x ++ [.fork] else s.forkChan y x) =
          countFork .forkReq (s.forkChan y x) := by
        split_ifs
        · exact cf_app_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; right; left; simp [hEmpty]
      · simp only [h1, ite_false]; exact hInv.fchan_shape x y hA
    · intro x hE y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd hE hNotEat
      · simp [h1, hInv.eating_holds x hE y hA]
    · intro x y hA hC; dsimp only at hC
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩; exact hInv.freq_active_not_thinking x y hA (Or.inr ⟨hReq, hF⟩)
      · rcases hC with ⟨hFx, hCx⟩ | hW
        · by_cases h2 : x = u ∧ y = v
          · rcases h2 with ⟨rfl, rfl⟩; simp at hFx
          · simp [h2] at hFx; exact hInv.clean_not_thinking x y hA (Or.inl ⟨hFx, hCx⟩)
        · simp [h1] at hW; exact hInv.clean_not_thinking x y hA (Or.inr hW)
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : s.holdsForkReq x y = true ∨ countFork .forkReq (s.forkChan x y) > 0 := by
        rcases hR with hR1 | hR2
        · exact Or.inl hR1
        · by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp [cf_app_ne (show ForkMsg.forkReq ≠ ForkMsg.fork by decide)] at hR2; exact Or.inr hR2
          · simp [h] at hR2; exact Or.inr hR2
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩
        rcases hOldR with hR1 | hR2
        · rw [hNoReqVU.1] at hR1; cases hR1
        · omega
      · simp [h1]; exact hInv.freq_not_behind_fork x y hA hOldR
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : countFork .forkReq (s.forkChan x y) > 0 := by
        by_cases h : x = u ∧ y = v
        · rcases h with ⟨rfl, rfl⟩
          simp [cf_app_ne (show ForkMsg.forkReq ≠ ForkMsg.fork by decide)] at hR; exact hR
        · simp [h] at hR; exact hR
      by_cases h1 : x = u ∧ y = v
      · simp [h1]
      · simp [h1, hInv.freq_chan_no_fork x y hA hOldR]
    · intro x y hA hR; dsimp only at hR
      rcases hR with hR1 | ⟨hR2, hR3⟩
      · have hOldR : countFork .forkReq (s.forkChan x y) > 0 := by
          by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp [cf_app_ne (show ForkMsg.forkReq ≠ ForkMsg.fork by decide)] at hR1; exact hR1
          · simp [h] at hR1; exact hR1
        exact hInv.freq_active_not_thinking x y hA (Or.inl hOldR)
      · by_cases h1 : y = u ∧ x = v
        · rcases h1 with ⟨rfl, rfl⟩; simp at hR3
        · simp [h1] at hR3; exact hInv.freq_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc; exact hInv.prec_acyclic x (dp_transGen_mono hPrecImp hCyc)
  | recvFork u v rest hAdj hChan =>
    have hne := badj_ne G hAdj
    have hFSum := hInv.fork_sum u v hAdj
    rw [hChan, cf_cons_self] at hFSum
    have hRestNoF : countFork .fork rest = 0 := by omega
    have hNoFu : s.holdsFork u v = false := by cases h : s.holdsFork u v <;> simp [h] at hFSum ⊢; omega
    have hNoFv : s.holdsFork v u = false := by cases h : s.holdsFork v u <;> simp [h] at hFSum ⊢; omega
    have hNoFvu : countFork .fork (s.forkChan v u) = 0 := by omega
    have hPrecImp : ∀ x y, dpPrec G
        { s with
          holdsFork := fun a b => if a = v ∧ b = u then true else s.holdsFork a b
          forkClean := fun a b => if a = v ∧ b = u then true else s.forkClean a b
          forkChan := fun a b => if a = u ∧ b = v then rest else s.forkChan a b } x y →
        dpPrec G s x y := by
      intro x y hP; unfold dpPrec at hP ⊢; dsimp only at hP ⊢
      refine ⟨hP.1, ?_⟩
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl (by rw [hChan, cf_cons_self]; omega))
      · by_cases h2 : y = v ∧ x = u
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot1 : ¬ (y = x ∧ x = y) := fun h => hne h.2
          rcases hP.2 with ⟨hFx, _⟩ | hW | ⟨_, hDv, _⟩
          · simp [h1, hNoFu] at hFx
          · simp [hNot1, hNoFvu] at hW
          · simp at hDv
        · rcases hP.2 with ⟨hFx, hCx⟩ | hW | ⟨hFy, hDy, hNEy⟩
          · simp [h1] at hFx hCx; exact Or.inl ⟨hFx, hCx⟩
          · have hNotC : ¬ (y = u ∧ x = v) := fun h => h1 ⟨h.2, h.1⟩
            simp [hNotC] at hW; exact Or.inr (Or.inl hW)
          · simp [h2] at hFy hDy; exact Or.inr (Or.inr ⟨hFy, hDy, hNEy⟩)
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoFu, hNoFv, hChan, cf_cons_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoFu, hNoFv, hChan, cf_cons_self] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      have hS := hInv.freq_sum x y hA
      have hC1 : countFork .forkReq (if x = u ∧ y = v then rest else s.forkChan x y) = countFork .forkReq (s.forkChan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]
        · rfl
      have hC2 : countFork .forkReq (if y = u ∧ x = v then rest else s.forkChan y x) = countFork .forkReq (s.forkChan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.fchan_shape x y hA with h0 | h1' | h2' | h3'
        · rw [h0] at hChan; cases hChan
        · rw [h1'] at hChan; cases hChan; exact Or.inl rfl
        · rw [h2'] at hChan; cases hChan
        · rw [h3'] at hChan; cases hChan; exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [h1, ite_false]; exact hInv.fchan_shape x y hA
    · intro x hE y hA; dsimp only
      by_cases h1 : x = v ∧ y = u
      · simp [h1]
      · simp [h1, hInv.eating_holds x hE y hA]
    · intro x y hA hC; dsimp only at hC
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩; exact hInv.clean_not_thinking x y hA (Or.inr (by rw [hChan, cf_cons_self]; omega))
      · rcases hC with ⟨hFx, hCx⟩ | hW
        · simp [h1] at hFx hCx; exact hInv.clean_not_thinking x y hA (Or.inl ⟨hFx, hCx⟩)
        · have hNotC : ¬ (y = u ∧ x = v) := fun h => h1 ⟨h.2, h.1⟩
          simp [hNotC] at hW; exact hInv.clean_not_thinking x y hA (Or.inr hW)
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : s.holdsForkReq x y = true ∨ countFork .forkReq (s.forkChan x y) > 0 := by
        rcases hR with hR1 | hR2
        · exact Or.inl hR1
        · by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, ite_true] at hR2
            exact Or.inr (by rw [hChan, cf_cons_ne (by decide)]; exact hR2)
          · simp [h] at hR2; exact Or.inr hR2
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [hRestNoF]
      · simp [h1]; exact hInv.freq_not_behind_fork x y hA hOldR
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : countFork .forkReq (s.forkChan x y) > 0 := by
        by_cases h : x = u ∧ y = v
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ite_true] at hR; rw [hChan, cf_cons_ne (by decide)]; exact hR
        · simp [h] at hR; exact hR
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩
        have hZero := hInv.freq_not_behind_fork x y hA (Or.inr hOldR)
        rw [hChan, cf_cons_self] at hZero; omega
      · simp [h1, hInv.freq_chan_no_fork x y hA hOldR]
    · intro x y hA hR; dsimp only at hR
      rcases hR with hR1 | ⟨hR2, hR3⟩
      · have hOldR : countFork .forkReq (s.forkChan x y) > 0 := by
          by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, ite_true] at hR1; rw [hChan, cf_cons_ne (by decide)]; exact hR1
          · simp [h] at hR1; exact hR1
        exact hInv.freq_active_not_thinking x y hA (Or.inl hOldR)
      · by_cases h1 : y = v ∧ x = u
        · rcases h1 with ⟨rfl, rfl⟩
          have hZero := hInv.freq_not_behind_fork y x (G.symm x y ▸ hA) (Or.inl hR2)
          rw [hChan, cf_cons_self] at hZero; omega
        · simp [h1] at hR3; exact hInv.freq_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc; exact hInv.prec_acyclic x (dp_transGen_mono hPrecImp hCyc)
  | recvForkReq u v rest hAdj hChan =>
    have hne := badj_ne G hAdj
    have hRestNil : rest = [] := by
      rcases hInv.fchan_shape u v hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hChan; cases hChan
      · rw [h1] at hChan; cases hChan
      · rw [h2] at hChan; cases hChan; rfl
      · rw [h3] at hChan; cases hChan
    subst hRestNil
    have hRSum := hInv.freq_sum u v hAdj
    rw [hChan, cf_cons_self, cf_nil] at hRSum
    have hNoRv : s.holdsForkReq v u = false := by cases h : s.holdsForkReq v u <;> simp [h] at hRSum ⊢; omega
    have hPrecEq : ∀ x y, dpPrec G
        { s with
          holdsForkReq := fun a b => if a = v ∧ b = u then true else s.holdsForkReq a b
          forkChan := fun a b => if a = u ∧ b = v then [] else s.forkChan a b } x y ↔
        dpPrec G s x y := by
      intro x y; unfold dpPrec; dsimp only
      by_cases h : y = u ∧ x = v
      · rcases h with ⟨rfl, rfl⟩; simp [hChan, cf_cons_ne (show ForkMsg.fork ≠ ForkMsg.forkReq by decide), cf_nil]
      · simp [h]
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      ?_, ?_, ?_, hInv.eating_holds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      have hC1 : countFork .fork (if x = u ∧ y = v then [] else s.forkChan x y) = countFork .fork (s.forkChan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]
        · rfl
      have hC2 : countFork .fork (if y = u ∧ x = v then [] else s.forkChan y x) = countFork .fork (s.forkChan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.freq_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoRv, hChan, cf_cons_self, cf_nil] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoRv, hChan, cf_cons_self, cf_nil] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · simp [h1]
      · simp only [h1, ite_false]; exact hInv.fchan_shape x y hA
    · intro x y hA hC; dsimp only at hC
      have hC' : (s.holdsFork x y = true ∧ s.forkClean x y = true) ∨ countFork .fork (s.forkChan y x) > 0 := by
        rcases hC with h1 | h2
        · exact Or.inl h1
        · by_cases h : y = u ∧ x = v
          · rcases h with ⟨rfl, rfl⟩; simp [cf_nil] at h2
          · simp [h] at h2; exact Or.inr h2
      exact hInv.clean_not_thinking x y hA hC'
    · intro x y hA hR; dsimp only at hR ⊢
      have hW : countFork .fork (if y = u ∧ x = v then [] else s.forkChan y x) = countFork .fork (s.forkChan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]
        · rfl
      rw [hW]
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩; rw [hChan, cf_cons_ne (by decide)]; rfl
      · rcases hR with hR1 | hR2
        · simp [h1] at hR1; exact hInv.freq_not_behind_fork x y hA (Or.inl hR1)
        · by_cases h2 : x = u ∧ y = v
          · rcases h2 with ⟨rfl, rfl⟩; simp [cf_nil] at hR2
          · simp [h2] at hR2; exact hInv.freq_not_behind_fork x y hA (Or.inr hR2)
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [cf_nil] at hR
      · simp [h1] at hR; exact hInv.freq_chan_no_fork x y hA hR
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact hInv.freq_active_not_thinking x y hA (Or.inl (by rw [hChan, cf_cons_self]; omega))
      · rcases hR with hR1 | ⟨hR2, hR3⟩
        · simp [h1] at hR1; exact hInv.freq_active_not_thinking x y hA (Or.inl hR1)
        · have hNot2 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [hNot2] at hR2; exact hInv.freq_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (dp_transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | enterEating u _ hAllF =>
    let s1 : DPConfig n := { s with dineStatus := Function.update s.dineStatus u .eating }
    have hNoIn : ∀ x : Fin n, ¬ dpPrec G s1 x u := by
      intro x hP
      have hAdj := G.symm x u ▸ hP.1
      have hFu := (hAllF x hAdj).1
      have hSum := hInv.fork_sum u x hAdj
      rcases hP.2 with ⟨hFx, _⟩ | hW | ⟨_, _, hNEu⟩
      · dsimp only [s1] at hFx; simp [hFu, hFx] at hSum; omega
      · dsimp only [s1] at hW; simp [hFu] at hSum; omega
      · exact hNEu (by simp [s1, Function.update])
    have hOther : ∀ x y : Fin n, x ≠ u → y ≠ u → dpPrec G s1 x y → dpPrec G s x y := by
      intro x y hx hy hP; unfold dpPrec at hP ⊢; dsimp only [s1] at hP ⊢
      rw [Function.update_of_ne hx, Function.update_of_ne hy] at hP; exact hP
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, ?_, ?_, hInv.freq_not_behind_fork,
      hInv.freq_chan_no_fork, ?_, ?_⟩
    · intro x hE v hA; dsimp only at hE
      by_cases hx : x = u
      · subst hx; exact (hAllF v hA).1
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hA
    · intro x v hA hC; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hA hC
    · intro x v hA hR; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.freq_active_not_thinking x v hA hR
    · exact dp_acyclic_source hInv.prec_acyclic hNoIn hOther
  | exitEating u hEat _ =>
    let s1 : DPConfig n :=
      { s with
        dineStatus := Function.update s.dineStatus u .thinking
        forkClean := fun a b => if a = u then false else s.forkClean a b }
    have hNoOut : ∀ y : Fin n, ¬ dpPrec G s1 u y := by
      intro y hP
      have hAdj := hP.1
      have hFu := hInv.eating_holds u hEat y hAdj
      have hSum := hInv.fork_sum u y hAdj
      rcases hP.2 with ⟨_, hCu⟩ | hW | ⟨hFy, _, _⟩
      · simp [s1, Function.update] at hCu
      · dsimp only [s1] at hW; simp [hFu] at hSum; omega
      · dsimp only [s1] at hFy; simp [hFu, hFy] at hSum; omega
    have hOther : ∀ x y : Fin n, x ≠ u → y ≠ u → dpPrec G s1 x y → dpPrec G s x y := by
      intro x y hx hy hP; unfold dpPrec at hP ⊢; dsimp only [s1] at hP ⊢
      rw [Function.update_of_ne hx, Function.update_of_ne hy] at hP
      simp [hx, hy] at hP; exact hP
    refine ⟨hInv.bottle_sum, hInv.breq_sum, hInv.bchan_shape, hInv.drinking_holds, hInv.needed_valid,
      hInv.fork_sum, hInv.freq_sum, hInv.fchan_shape, ?_, ?_, hInv.freq_not_behind_fork,
      hInv.freq_chan_no_fork, ?_, ?_⟩
    · intro x hE v hA; dsimp only at hE
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hE
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hA
    · intro x v hA hC; dsimp only at hC ⊢
      by_cases hx : x = u
      · subst hx
        have hFu := hInv.eating_holds x hEat v hA
        have hSum := hInv.fork_sum x v hA
        rcases hC with ⟨_, hClean⟩ | hW
        · simp at hClean
        · simp [hFu] at hSum; omega
      · simp [hx] at hC; rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hA hC
    · intro x v hA hR; dsimp only
      by_cases hx : x = u
      · subst hx
        have hFu := hInv.eating_holds x hEat v hA
        have hSum := hInv.fork_sum x v hA
        rcases hR with hR1 | ⟨_, hFv⟩
        · have hNoF := hInv.freq_chan_no_fork x v hA hR1; rw [hFu] at hNoF; cases hNoF
        · dsimp only at hFv; simp [hFu, hFv] at hSum; omega
      · rw [Function.update_of_ne hx]; exact hInv.freq_active_not_thinking x v hA hR
    · exact dp_acyclic_sink hInv.prec_acyclic hNoOut hOther

private lemma dpInv_reach {n : Nat} {G : BottleGraph n} {s : DPConfig n}
    (hReach : DPReach G s) : DPInv G s := by
  induction hReach with
  | refl => exact dpInv_init G
  | tail _ hStep ih => obtain ⟨_, hS⟩ := hStep; exact dpInv_step ih hS

/-- **Chandy–Misra (1984) Bottle & Fork Conservation (Lynch §20.2.5)**:
    On every conflict edge `{u, v}`, both the bottle token and the bottle-request
    token are strictly conserved with total count `1`. -/
theorem dp_bottle_conservation {n : Nat} (G : BottleGraph n) {s : DPConfig n}
    (hReach : DPReach G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    ((if s.holdsBottle u v then 1 else 0) + (if s.holdsBottle v u then 1 else 0) +
      countBottle .bottle (s.bottleChan u v) + countBottle .bottle (s.bottleChan v u) = 1) ∧
    ((if s.holdsBottleReq u v then 1 else 0) + (if s.holdsBottleReq v u then 1 else 0) +
      countBottle .bottleReq (s.bottleChan u v) + countBottle .bottleReq (s.bottleChan v u) = 1) :=
  ⟨(dpInv_reach hReach).bottle_sum u v hAdj, (dpInv_reach hReach).breq_sum u v hAdj⟩

/-- **Chandy–Misra (1984) Drinking Mutual Exclusion Safety (Lynch §20.2.5)**:
    No two adjacent philosophers simultaneously drink while both needing their
    shared bottle `{u, v}`. -/
theorem dp_mutex_safety {n : Nat} (G : BottleGraph n) {s : DPConfig n}
    (hReach : DPReach G s) {u v : Fin n} (hAdj : G.adj u v = true)
    (huD : s.drinkStatus u = .drinking) (hvD : s.drinkStatus v = .drinking)
    (huN : s.needed u v = true) (hvN : s.needed v u = true) : False := by
  have hInv := dpInv_reach hReach
  have hBu := hInv.drinking_holds u huD v huN
  have hBv := hInv.drinking_holds v hvD u hvN
  have hSum := hInv.bottle_sum u v hAdj
  simp [hBu, hBv] at hSum; omega

/-- 4-node path graph `0 — 1 — 2 — 3` used to witness Drinking Philosophers'
    concurrency advantage over Dining Philosophers. -/
def path4Graph : BottleGraph 4 where
  adj u v := decide ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
                     (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
                     (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- **Chandy–Misra (1984) Concurrency Advantage over Dining Philosophers (Lynch §20.2.5)**:
    On `path4Graph` (`0 — 1 — 2 — 3`), the adjacent philosophers `1` and `2`
    (`path4Graph.adj 1 2 = true`) can **simultaneously** enter `.drinking` in a
    reachable configuration when `1` needs only `{0, 1}` and `2` needs only
    `{2, 3}` (whereas in Dining Philosophers, `cm_mutex_safety` forbids adjacent
    nodes from ever eating simultaneously). -/
theorem dp_concurrency_advantage :
    ∃ s : DPConfig 4,
      DPReach path4Graph s ∧
      path4Graph.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
      s.drinkStatus ⟨1, by omega⟩ = .drinking ∧
      s.drinkStatus ⟨2, by omega⟩ = .drinking ∧
      s.needed ⟨1, by omega⟩ ⟨0, by omega⟩ = true ∧
      s.needed ⟨1, by omega⟩ ⟨2, by omega⟩ = false ∧
      s.needed ⟨2, by omega⟩ ⟨3, by omega⟩ = true ∧
      s.needed ⟨2, by omega⟩ ⟨1, by omega⟩ = false := by
  let p0 : Fin 4 := ⟨0, by omega⟩
  let p1 : Fin 4 := ⟨1, by omega⟩
  let p2 : Fin 4 := ⟨2, by omega⟩
  let p3 : Fin 4 := ⟨3, by omega⟩
  let need1 : Fin 4 → Bool := fun v => decide (v = p0)
  let need2 : Fin 4 → Bool := fun v => decide (v = p3)
  let s0 := dpInit path4Graph
  -- Step 1: p1 becomes thirsty needing {p0, p1} (p1 already holds bottle {p0, p1} since 0 < 1!)
  have h1 : DPStep path4Graph s0 (.enterThirsty p1 need1)
      { s0 with
        drinkStatus := Function.update s0.drinkStatus p1 .thirsty
        needed := Function.update s0.needed p1 need1 } :=
    DPStep.enterThirsty s0 p1 need1 rfl rfl (by intro v hv; fin_cases v <;> simp [need1, p0, p1, path4Graph] at hv ⊢)
  let s1 : DPConfig 4 :=
    { s0 with
      drinkStatus := Function.update s0.drinkStatus p1 .thirsty
      needed := Function.update s0.needed p1 need1 }
  -- Step 2: p1 immediately enters drinking!
  have h2 : DPStep path4Graph s1 (.enterDrinking p1)
      { s1 with drinkStatus := Function.update s1.drinkStatus p1 .drinking } :=
    DPStep.enterDrinking s1 p1 (by simp [s1, Function.update]) (by
      intro v hv
      fin_cases v <;> simp [s1, s0, dpInit, need1, p0, p1, path4Graph, Function.update] at hv ⊢)
  let s2 : DPConfig 4 := { s1 with drinkStatus := Function.update s1.drinkStatus p1 .drinking }
  -- Step 3: p2 becomes thirsty needing {p2, p3}
  have h3 : DPStep path4Graph s2 (.enterThirsty p2 need2)
      { s2 with
        drinkStatus := Function.update s2.drinkStatus p2 .thirsty
        needed := Function.update s2.needed p2 need2 } :=
    DPStep.enterThirsty s2 p2 need2 (by simp [s2, s1, s0, dpInit, p1, p2, Function.update]) rfl
      (by intro v hv; fin_cases v <;> simp [need2, p3, p2, path4Graph] at hv ⊢)
  let s3 : DPConfig 4 :=
    { s2 with
      drinkStatus := Function.update s2.drinkStatus p2 .thirsty
      needed := Function.update s2.needed p2 need2 }
  -- Step 4: p2 sends bottleReq to p3
  have h4 : DPStep path4Graph s3 (.sendBottleReq p2 p3)
      { s3 with
        holdsBottleReq := fun a b => if a = p2 ∧ b = p3 then false else s3.holdsBottleReq a b
        bottleChan := fun a b => if a = p2 ∧ b = p3 then s3.bottleChan a b ++ [.bottleReq] else s3.bottleChan a b } :=
    DPStep.sendBottleReq s3 p2 p3 (by decide)
      (by simp [s3, Function.update])
      (by simp [s3, need2, p3, Function.update])
      (by simp [s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
      (by simp [s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
  let s4 : DPConfig 4 :=
    { s3 with
      holdsBottleReq := fun a b => if a = p2 ∧ b = p3 then false else s3.holdsBottleReq a b
      bottleChan := fun a b => if a = p2 ∧ b = p3 then s3.bottleChan a b ++ [.bottleReq] else s3.bottleChan a b }
  -- Step 5: p3 receives bottleReq from p2
  have h5 : DPStep path4Graph s4 (.recvBottleReq p2 p3)
      { s4 with
        holdsBottleReq := fun a b => if a = p3 ∧ b = p2 then true else s4.holdsBottleReq a b
        bottleChan := fun a b => if a = p2 ∧ b = p3 then [] else s4.bottleChan a b } :=
    DPStep.recvBottleReq s4 p2 p3 [] (by decide) (by simp [s4, s3, s2, s1, s0, dpInit])
  let s5 : DPConfig 4 :=
    { s4 with
      holdsBottleReq := fun a b => if a = p3 ∧ b = p2 then true else s4.holdsBottleReq a b
      bottleChan := fun a b => if a = p2 ∧ b = p3 then [] else s4.bottleChan a b }
  -- Step 6: p3 sends bottle {p2, p3} to p2 (p3 does not need it!)
  have h6 : DPStep path4Graph s5 (.sendBottle p3 p2)
      { s5 with
        holdsBottle := fun a b => if a = p3 ∧ b = p2 then false else s5.holdsBottle a b
        bottleChan := fun a b => if a = p3 ∧ b = p2 then s5.bottleChan a b ++ [.bottle] else s5.bottleChan a b } :=
    DPStep.sendBottle s5 p3 p2 (by decide)
      (by simp [s5, s4, s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
      (by simp [s5])
      (Or.inl (by simp [s5, s4, s3, s2, s1, s0, dpInit, p1, p2, p3, Function.update]))
  let s6 : DPConfig 4 :=
    { s5 with
      holdsBottle := fun a b => if a = p3 ∧ b = p2 then false else s5.holdsBottle a b
      bottleChan := fun a b => if a = p3 ∧ b = p2 then s5.bottleChan a b ++ [.bottle] else s5.bottleChan a b }
  -- Step 7: p2 receives bottle {p2, p3} from p3
  have h7 : DPStep path4Graph s6 (.recvBottle p3 p2)
      { s6 with
        holdsBottle := fun a b => if a = p2 ∧ b = p3 then true else s6.holdsBottle a b
        bottleChan := fun a b => if a = p3 ∧ b = p2 then [] else s6.bottleChan a b } :=
    DPStep.recvBottle s6 p3 p2 [] (by decide) (by simp [s6, s5, s4, s3, s2, s1, s0, dpInit, p2, p3])
  let s7 : DPConfig 4 :=
    { s6 with
      holdsBottle := fun a b => if a = p2 ∧ b = p3 then true else s6.holdsBottle a b
      bottleChan := fun a b => if a = p3 ∧ b = p2 then [] else s6.bottleChan a b }
  -- Step 8: p2 enters drinking while p1 is STILL drinking!
  have h8 : DPStep path4Graph s7 (.enterDrinking p2)
      { s7 with drinkStatus := Function.update s7.drinkStatus p2 .drinking } :=
    DPStep.enterDrinking s7 p2 (by simp [s7, s6, s5, s4, s3, Function.update]) (by
      intro v hv
      fin_cases v <;> simp [s7, s6, s5, s4, s3, s2, s1, s0, dpInit, need2, p2, p3, Function.update] at hv ⊢)
  let s8 : DPConfig 4 := { s7 with drinkStatus := Function.update s7.drinkStatus p2 .drinking }
  have hReach8 : DPReach path4Graph s8 := by
    refine Relation.ReflTransGen.tail ?_ ⟨_, h8⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h7⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h6⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h5⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h4⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h3⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h2⟩
    exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨_, h1⟩
  refine ⟨s8, hReach8, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s8, s7, s6, s5, s4, s3, s2, p1, p2, Function.update]
  · simp [s8, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, need1, p0, p1, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, need1, p0, p1, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, need2, p2, p3, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, need2, p2, p3, Function.update]

/-- Infinite weakly fair execution of Chandy–Misra (1984) Drinking Philosophers. -/
structure DPFairRun {n : Nat} (G : BottleGraph n) where
  state : Nat → DPConfig n
  act : Nat → DPAction n
  init : state 0 = dpInit G
  step : ∀ k, DPStep G (state k) (act k) (state (k + 1))
  -- Drinking-layer weak fairness
  fair_sendBottleReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).drinkStatus u = .thirsty ∧ (state m).needed u v = true ∧
      (state m).holdsBottle u v = false ∧ (state m).holdsBottleReq u v = true) →
    ∃ m ≥ k, act m = .sendBottleReq u v
  fair_sendBottle : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).holdsBottle u v = true ∧ (state m).holdsBottleReq u v = true ∧
      ((state m).needed u v = false ∨ ((state m).drinkStatus u ≠ .drinking ∧ ¬ dpPrec G (state m) u v))) →
    ∃ m ≥ k, act m = .sendBottle u v
  fair_recvBottle : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).bottleChan u v = .bottle :: rest) →
    ∃ m ≥ k, act m = .recvBottle u v
  fair_recvBottleReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).bottleChan u v = .bottleReq :: rest) →
    ∃ m ≥ k, act m = .recvBottleReq u v
  fair_enterDrinking : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).drinkStatus u = .thirsty ∧
      ∀ v : Fin n, (state m).needed u v = true →
        (state m).holdsBottle u v = true ∧ ¬ ((state m).holdsBottleReq u v = true ∧ ¬ dpPrec G (state m) u v)) →
    ∃ m ≥ k, act m = .enterDrinking u
  fair_exitDrinking : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).drinkStatus u = .drinking) →
    ∃ m ≥ k, act m = .exitDrinking u
  -- Dining-layer weak fairness
  fair_enterHungry : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).dineStatus u = .thinking ∧ (state m).drinkStatus u = .thirsty) →
    ∃ m ≥ k, act m = .enterHungry u
  fair_sendForkReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).dineStatus u = .hungry ∧ (state m).holdsFork u v = false ∧ (state m).holdsForkReq u v = true) →
    ∃ m ≥ k, act m = .sendForkReq u v
  fair_sendFork : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).dineStatus u ≠ .eating ∧ (state m).holdsFork u v = true ∧
      (state m).forkClean u v = false ∧ (state m).holdsForkReq u v = true) →
    ∃ m ≥ k, act m = .sendFork u v
  fair_recvFork : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).forkChan u v = .fork :: rest) →
    ∃ m ≥ k, act m = .recvFork u v
  fair_recvForkReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).forkChan u v = .forkReq :: rest) →
    ∃ m ≥ k, act m = .recvForkReq u v
  fair_enterEating : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).dineStatus u = .hungry ∧
      ∀ v : Fin n, G.adj u v = true →
        (state m).holdsFork u v = true ∧ ¬ ((state m).forkClean u v = false ∧ (state m).holdsForkReq u v = true)) →
    ∃ m ≥ k, act m = .enterEating u
  fair_exitEating : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).dineStatus u = .eating ∧ (state m).drinkStatus u ≠ .thirsty) →
    ∃ m ≥ k, act m = .exitEating u

private lemma dpFairRun_reach {n : Nat} {G : BottleGraph n} (r : DPFairRun G) (k : Nat) :
    DPReach G (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact Relation.ReflTransGen.refl
  | succ m ih => exact Relation.ReflTransGen.tail ih ⟨r.act m, r.step m⟩

private lemma dp_exists_source {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (hAcyc : ∀ x, ¬ Relation.TransGen R x x) (S : Finset α) (hNE : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, ¬ R v u := by
  classical
  induction hCard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    obtain ⟨a, haS⟩ := hNE
    by_cases hMin : ∀ v ∈ S, ¬ R v a
    · exact ⟨a, haS, hMin⟩
    · push Not at hMin
      obtain ⟨b, hbS, hba⟩ := hMin
      let T := S.filter (fun x => Relation.TransGen R x a)
      have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbS, Relation.TransGen.single hba⟩
      have hSub : T ⊆ S.erase a := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxa⟩
        refine Finset.mem_erase.mpr ⟨?_, hxS⟩
        intro hEq; subst hEq; exact hAcyc x hxa
      have hTlt : T.card < m := by
        have h1 := Finset.card_le_card hSub
        rw [Finset.card_erase_of_mem haS] at h1
        have hPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
        omega
      obtain ⟨u, huT, huMin⟩ := ih T.card hTlt T ⟨b, hbT⟩ rfl
      rcases Finset.mem_filter.mp huT with ⟨huS, hua⟩
      refine ⟨u, huS, fun v hvS hvu => huMin v ?_ hvu⟩
      exact Finset.mem_filter.mpr ⟨hvS, Relation.TransGen.head hvu hua⟩

/-- **Chandy–Misra (1984) Drinking Philosophers Starvation-Freedom / Liveness (Lynch §20.2.5)**:
    In every weakly fair execution `r`, every thirsty philosopher eventually enters `.drinking`. -/
theorem dp_liveness {n : Nat} (G : BottleGraph n) (r : DPFairRun G)
    (i0 : Fin n) (k0 : Nat) (hThirsty0 : (r.state k0).drinkStatus i0 = .thirsty) :
    ∃ K ≥ k0, (r.state K).drinkStatus i0 = .drinking := by
  classical
  -- Step 1: Any drinking philosopher eventually exits `.drinking` to `.tranquil`.
  have hDrinkExits : ∀ (u : Fin n) (k : Nat), (r.state k).drinkStatus u = .drinking →
      ∃ k1 > k, (r.state k1).drinkStatus u = .tranquil := by
    intro u k hDk
    by_contra hNo; push Not at hNo
    have hStayD : ∀ m ≥ k, (r.state m).drinkStatus u = .drinking := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hDk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hDk
        · have hDm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ hTr _ _ =>
            by_cases hx : u = x
            · subst hx; rw [hDm] at hTr; cases hTr
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | exitDrinking x _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | _ => exact hDm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitDrinking u k hStayD
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitDrinking _ => exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 2: Any `.bottle` message in `bottleChan a b` is eventually delivered.
  have hBottleDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countBottle .bottle ((r.state k).bottleChan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsBottle b a = true := by
    intro a b k hAdj hIn
    have hHead : ∀ m, countBottle .bottle ((r.state m).bottleChan a b) > 0 →
        ∃ rest, (r.state m).bottleChan a b = .bottle :: rest := by
      intro m hPos
      rcases (dpInv_reach (dpFairRun_reach r m)).bchan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countBottle] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countBottle] at hPos
      · exact ⟨[.bottleReq], h3⟩
    have hEx : ∃ m ≥ k, r.act m = .recvBottle a b := by
      by_contra hNo
      have hStay : ∀ m ≥ k, ∃ rest, (r.state m).bottleChan a b = .bottle :: rest := by
        intro m hm
        apply hHead
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨_, hH0⟩ := hHead m' hPm
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | sendBottleReq x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide), hPm]
              · simp [h1, hPm]
            | sendBottle x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_self]
              · simp [h1, hPm]
            | recvBottle x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
              · dsimp only; simp [h1, hPm]
            | recvBottleReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
              · dsimp only; simp [h1, hPm]
            | _ => exact hPm
      exact hNo (r.fair_recvBottle a b k hAdj hStay)
    obtain ⟨m, hmGe, hActM⟩ := hEx
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvBottle => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
  -- Step 3 (Bridge Lemma): If `u` is `.eating` in the dining layer AND `.thirsty` at `k`,
  -- then `u` eventually enters `.drinking`!
  have hEatThirstyDrinks : ∀ (u : Fin n) (k : Nat),
      (r.state k).dineStatus u = .eating → (r.state k).drinkStatus u = .thirsty →
      ∃ K ≥ k, (r.state K).drinkStatus u = .drinking := by
    intro u k hEk hTk
    by_contra hNeverD; push Not at hNeverD
    -- `u` stays `.thirsty`, `needed u` is constant, AND `u` stays `.eating` forever (since `exitEating` requires `≠ .thirsty`)!
    have hStayTE : ∀ m ≥ k, (r.state m).drinkStatus u = .thirsty ∧
        (r.state m).needed u = (r.state k).needed u ∧ (r.state m).dineStatus u = .eating := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTk, rfl, hEk⟩
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact ⟨hTk, rfl, hEk⟩
        · obtain ⟨hTm, hNm, hEm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ hTr _ _ =>
            by_cases hx : u = x
            · subst hx; rw [hTm] at hTr; cases hTr
            · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverD (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | exitDrinking x hDr =>
            by_cases hx : u = x
            · subst hx; rw [hTm] at hDr; cases hDr
            · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterHungry x hTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update, hTm, hNm]
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | exitEating x _ hNT =>
            by_cases hx : u = x
            · subst hx; exact absurd hTm hNT
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | _ => exact ⟨hTm, hNm, hEm⟩
    -- Since `u` stays `.eating` forever, `u` holds EVERY fork `(u, v)` and every neighbor `v` has `holdsFork v u = false`!
    have hHoldsAllForks : ∀ m ≥ k, ∀ v : Fin n, G.adj u v = true →
        (r.state m).holdsFork u v = true ∧ (r.state m).holdsFork v u = false := by
      intro m hm v hAdj
      have hInvM := dpInv_reach (dpFairRun_reach r m)
      have hFu := hInvM.eating_holds u (hStayTE m hm).2.2 v hAdj
      have hSum := hInvM.fork_sum u v hAdj
      refine ⟨hFu, ?_⟩
      cases h : (r.state m).holdsFork v u <;> simp [hFu, h] at hSum ⊢; omega
    -- For every bottle `(u, v)` that `u` needs, once `u` holds it, `u` NEVER yields it (since `needed u v = true` and `holdsFork u v = true`)!
    have hBottlePersist : ∀ (v : Fin n) (k1 : Nat), (r.state k).needed u v = true → k ≤ k1 →
        (r.state k1).holdsBottle u v = true → ∀ m ≥ k1, (r.state m).holdsBottle u v = true := by
      intro v k1 hNeed hk1 hB1 m hm
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNeed
      induction m with
      | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact hB1
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hB1
        · have hBm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | sendBottle x y _ _ _ hY =>
            by_cases h1 : u = x ∧ v = y
            · rcases h1 with ⟨rfl, rfl⟩
              rcases hY with hNoN | ⟨_, hNoF⟩
              · have hNm : (r.state m').needed u v = true := by rw [(hStayTE m' (by omega)).2.1]; exact hNeed
                rw [hNm] at hNoN; cases hNoN
              · exact False.elim (hNoF ⟨hAdj, Or.inl ⟨(hHoldsAllForks m' (by omega) v hAdj).1, Or.inl (hStayTE m' (by omega)).2.2⟩⟩)
            · dsimp only; simp [h1, hBm]
          | recvBottle x y _ _ _ =>
            dsimp only
            by_cases h1 : u = y ∧ v = x
            · simp [h1]
            · simp [h1, hBm]
          | _ => exact hBm
    -- Every bottle `(u, v)` that `u` needs is eventually held by `u`!
    have hGetBottle : ∀ v : Fin n, (r.state k).needed u v = true →
        ∃ kv ≥ k, (r.state kv).holdsBottle u v = true := by
      intro v hNeed
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNeed
      have hAdj' := G.symm u v ▸ hAdj
      by_cases hEverHold : ∃ m ≥ k, (r.state m).holdsBottle u v = true
      · exact hEverHold
      · by_cases hEverSent : ∃ m ≥ k, countBottle .bottle ((r.state m).bottleChan v u) > 0
        · obtain ⟨m, hmGe, hWm⟩ := hEverSent
          obtain ⟨k1, hk1Gt, hB1⟩ := hBottleDeliver v u m hAdj' hWm
          exact ⟨k1, by omega, hB1⟩
        · push Not at hEverHold hEverSent
          exfalso
          -- Neither `u` nor `bottleChan v u` ever has the bottle, and `bottleChan u v` has no bottle once `v` holds it!
          have hNoB_uv : ∀ m ≥ k, countBottle .bottle ((r.state m).bottleChan u v) = 0 →
              ∀ j ≥ m, (r.state j).holdsBottle v u = true ∧ countBottle .bottle ((r.state j).bottleChan u v) = 0 := by
            intro m hm hZ0 j hj
            have hSum0 := (dpInv_reach (dpFairRun_reach r m)).bottle_sum u v hAdj
            have hU0 := hEverHold m hm
            have hVu0 := hEverSent m hm
            have hBv0 : (r.state m).holdsBottle v u = true := by
              cases h : (r.state m).holdsBottle v u <;> simp [hU0, h, hZ0] at hSum0 ⊢; omega
            induction j with
            | zero => have : m = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hBv0, hZ0⟩
            | succ j' ihj =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact ⟨hBv0, hZ0⟩
              · obtain ⟨hBj, hZj⟩ := ihj (Nat.lt_succ_iff.mp hLt)
                have hSj := r.step j'
                generalize hActJ : r.act j' = aJ at hSj
                generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                cases hSj with
                | sendBottleReq x y _ _ _ _ _ =>
                  refine ⟨hBj, ?_⟩; dsimp only
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide), hZj]
                  · simp [h1, hZj]
                | sendBottle x y _ hBx _ _ =>
                  by_cases h1 : v = x ∧ u = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countBottle .bottle ((r.state (j' + 1)).bottleChan v u) > 0 := by
                      rw [hSJ1]; simp [cb_app_self]
                    have := hEverSent (j' + 1) (by omega); omega
                  · by_cases h2 : u = x ∧ v = y
                    · rcases h2 with ⟨rfl, rfl⟩; exact absurd hBx (hEverHold j' (by omega))
                    · dsimp only; simp [h1, h2, hBj, hZj]
                | recvBottle x y _ _ hC =>
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩; rw [hC, cb_cons_self] at hZj; omega
                  · dsimp only; simp [h1, hZj]; by_cases h2 : v = y ∧ u = x <;> simp [h2, hBj]
                | recvBottleReq x y _ _ hC =>
                  refine ⟨hBj, ?_⟩; dsimp only
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    rw [hC, cb_cons_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide)] at hZj
                    simp [hZj]
                  · simp [h1, hZj]
                | _ => exact ⟨hBj, hZj⟩
          -- First get a step `kB ≥ k` where `v` holds the bottle (if bottle is on `bottleChan u v` at `k`, deliver it!)
          have hExVB : ∃ kB ≥ k, (r.state kB).holdsBottle v u = true ∧ countBottle .bottle ((r.state kB).bottleChan u v) = 0 := by
            by_cases hZ : countBottle .bottle ((r.state k).bottleChan u v) = 0
            · exact ⟨k, le_rfl, hNoB_uv k le_rfl hZ k le_rfl⟩
            · obtain ⟨k1, hk1Gt, hBv1⟩ := hBottleDeliver u v k hAdj (Nat.pos_of_ne_zero hZ)
              have hSum1 := (dpInv_reach (dpFairRun_reach r k1)).bottle_sum u v hAdj
              have hZ1 : countBottle .bottle ((r.state k1).bottleChan u v) = 0 := by simp [hBv1] at hSum1; omega
              exact ⟨k1, by omega, hBv1, hZ1⟩
          obtain ⟨kB, hkBGe, _, hZ_kB⟩ := hExVB
          have hVHoldAll : ∀ j ≥ kB, (r.state j).holdsBottle v u = true ∧ countBottle .bottle ((r.state j).bottleChan u v) = 0 :=
            hNoB_uv kB hkBGe hZ_kB
          -- Deliver bottleReq to `v`!
          have hDeliverBReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ kB →
              (∀ j ≥ m0, countBottle .bottle ((r.state j).bottleChan a b) = 0) →
              countBottle .bottleReq ((r.state m0).bottleChan a b) > 0 →
              ∃ m1 > m0, (r.state m1).holdsBottleReq b a = true := by
            intro a b m0 hAab hm0 hNoBChan hPos0
            have hHeadR : ∀ j ≥ m0, countBottle .bottleReq ((r.state j).bottleChan a b) > 0 →
                ∃ rest, (r.state j).bottleChan a b = .bottleReq :: rest := by
              intro j hj hPos
              rcases (dpInv_reach (dpFairRun_reach r j)).bchan_shape a b hAab with h0 | h1 | h2 | h3
              · rw [h0] at hPos; simp [countBottle] at hPos
              · rw [h1] at hPos; simp [countBottle] at hPos
              · exact ⟨[], h2⟩
              · have hZ := hNoBChan j hj; rw [h3] at hZ; simp [countBottle] at hZ
            have hEx : ∃ m ≥ m0, r.act m = .recvBottleReq a b := by
              by_contra hNo
              have hStay : ∀ j ≥ m0, ∃ rest, (r.state j).bottleChan a b = .bottleReq :: rest := by
                intro j hj
                apply hHeadR j hj
                induction j with
                | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact hPos0
                | succ j' ihj =>
                  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                  · exact hPos0
                  · have hPj := ihj (Nat.lt_succ_iff.mp hLt)
                    obtain ⟨_, hH0⟩ := hHeadR j' (Nat.lt_succ_iff.mp hLt) hPj
                    have hSj := r.step j'
                    generalize hActJ : r.act j' = aJ at hSj
                    generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                    cases hSj with
                    | sendBottleReq x y _ _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_self]
                      · simp [h1, hPj]
                    | sendBottle x y _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottleReq ≠ BottleMsg.bottle by decide), hPj]
                      · simp [h1, hPj]
                    | recvBottle x y _ _ hC =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                      · dsimp only; simp [h1, hPj]
                    | recvBottleReq x y _ _ _ =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨j', Nat.lt_succ_iff.mp hLt, hActJ⟩ hNo
                      · dsimp only; simp [h1, hPj]
                    | _ => exact hPj
              exact hNo (r.fair_recvBottleReq a b m0 hAab hStay)
            obtain ⟨m, hmGe, hActM⟩ := hEx
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | recvBottleReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
          have hFromUReq : ∀ m0 ≥ kB, (r.state m0).holdsBottleReq u v = true →
              ∃ kR ≥ kB, (r.state kR).holdsBottleReq v u = true := by
            intro m0 hm0 hRU0
            have hEx : ∃ m ≥ m0, r.act m = .sendBottleReq u v := by
              by_contra hNo
              have hStay : ∀ j ≥ m0, (r.state j).drinkStatus u = .thirsty ∧ (r.state j).needed u v = true ∧
                  (r.state j).holdsBottle u v = false ∧ (r.state j).holdsBottleReq u v = true := by
                intro j hj
                refine ⟨(hStayTE j (by omega)).1, by rw [(hStayTE j (by omega)).2.1]; exact hNeed,
                  Bool.eq_false_iff.mpr (hEverHold j (by omega)), ?_⟩
                induction j with
                | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact hRU0
                | succ j' ihj =>
                  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                  · exact hRU0
                  · have hRj := ihj (Nat.lt_succ_iff.mp hLt)
                    have hSj := r.step j'
                    generalize hActJ : r.act j' = aJ at hSj
                    generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                    cases hSj with
                    | sendBottleReq x y _ _ _ _ _ =>
                      by_cases h1 : u = x ∧ v = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨j', Nat.lt_succ_iff.mp hLt, hActJ⟩ hNo
                      · dsimp only; simp [h1, hRj]
                    | recvBottleReq x y _ _ _ =>
                      dsimp only
                      by_cases h1 : u = y ∧ v = x
                      · simp [h1]
                      · simp [h1, hRj]
                    | _ => exact hRj
              exact hNo (r.fair_sendBottleReq u v m0 hAdj hStay)
            obtain ⟨m, hmGe, hActM⟩ := hEx
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | sendBottleReq =>
              have hPos1 : countBottle .bottleReq ((r.state (m + 1)).bottleChan u v) > 0 := by
                rw [hS1]; simp [cb_app_self]
              obtain ⟨kR, hkRGt, hRV⟩ := hDeliverBReq u v (m + 1) hAdj (by omega)
                (fun j hj => (hVHoldAll j (by omega)).2) hPos1
              exact ⟨kR, by omega, hRV⟩
          have hBReqAtV : ∃ kR ≥ kB, (r.state kR).holdsBottleReq v u = true := by
            have hRSum := (dpInv_reach (dpFairRun_reach r kB)).breq_sum u v hAdj
            by_cases hRV : (r.state kB).holdsBottleReq v u = true
            · exact ⟨kB, le_rfl, hRV⟩
            · by_cases hRU : (r.state kB).holdsBottleReq u v = true
              · exact hFromUReq kB le_rfl hRU
              · by_cases hCuv : countBottle .bottleReq ((r.state kB).bottleChan u v) > 0
                · obtain ⟨kR, hkRGt, hR⟩ := hDeliverBReq u v kB hAdj le_rfl (fun j hj => (hVHoldAll j hj).2) hCuv
                  exact ⟨kR, by omega, hR⟩
                · have hCvu : countBottle .bottleReq ((r.state kB).bottleChan v u) > 0 := by
                    simp [hRV, hRU] at hRSum; omega
                  obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverBReq v u kB hAdj' le_rfl
                    (fun j hj => by have := hEverSent j (by omega); omega) hCvu
                  exact hFromUReq m1 (by omega) hRU1
          obtain ⟨kR, hkRGe, hRVkR⟩ := hBReqAtV
          -- `holdsBottleReq v u = true` persists forever from `kR` (since `v` holds the bottle forever)!
          have hRVAll : ∀ j ≥ kR, (r.state j).holdsBottleReq v u = true := by
            intro j hj
            induction j with
            | zero => have : kR = 0 := Nat.le_zero.mp hj; subst this; exact hRVkR
            | succ j' ihj =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact hRVkR
              · have hRj := ihj (Nat.lt_succ_iff.mp hLt)
                have hSj := r.step j'
                generalize hActJ : r.act j' = aJ at hSj
                generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                cases hSj with
                | sendBottleReq x y _ _ _ hNoB _ =>
                  by_cases h1 : v = x ∧ u = y
                  · rcases h1 with ⟨rfl, rfl⟩; rw [(hVHoldAll j' (by omega)).1] at hNoB; cases hNoB
                  · dsimp only; simp [h1, hRj]
                | recvBottleReq x y _ _ _ =>
                  dsimp only
                  by_cases h1 : v = y ∧ u = x
                  · simp [h1]
                  · simp [h1, hRj]
                | _ => exact hRj
          -- If `v` is drinking at `kR`, `v` exits at `kND`; from `kND` onward, `v` can NEVER drink with `needed v u = true`!
          have hYieldFrom : ∃ kND ≥ kR, ∀ j ≥ kND,
              (r.state j).needed v u = false ∨ ((r.state j).drinkStatus v ≠ .drinking ∧ ¬ dpPrec G (r.state j) v u) := by
            have hNotPrioV : ∀ j ≥ k, ¬ dpPrec G (r.state j) v u := by
              intro j hj hP
              have hInvJ := dpInv_reach (dpFairRun_reach r j)
              have hFu := (hHoldsAllForks j hj v hAdj).1
              have hSum := hInvJ.fork_sum u v hAdj
              rcases hP.2 with ⟨hFv, _⟩ | hW | ⟨_, _, hNEu⟩
              · simp [hFu, hFv] at hSum; omega
              · simp [hFu] at hSum; omega
              · exact hNEu (hStayTE j hj).2.2
            have hPersistYield : ∀ m0 ≥ kR,
                ((r.state m0).needed v u = false ∨ (r.state m0).drinkStatus v ≠ .drinking) →
                ∀ j ≥ m0, (r.state j).needed v u = false ∨ (r.state j).drinkStatus v ≠ .drinking := by
              intro m0 hm0 h0 j hj
              induction j with
              | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact h0
              | succ j' ihj =>
                rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                · exact h0
                · have hPrev := ihj (Nat.lt_succ_iff.mp hLt)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | enterThirsty x _ _ _ _ =>
                    by_cases hx : v = x
                    · subst hx; right; simp [Function.update]
                    · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact hPrev
                  | enterDrinking x _ hAllBx =>
                    by_cases hx : v = x
                    · subst hx
                      left
                      cases hN : (r.state j').needed v u with
                      | false => rfl
                      | true =>
                        exact absurd ⟨hRVAll j' (by omega), hNotPrioV j' (by omega)⟩ (hAllBx u hN).2
                    · dsimp only; rw [Function.update_of_ne hx]; exact hPrev
                  | exitDrinking x _ =>
                    by_cases hx : v = x
                    · subst hx; left; simp [Function.update]
                    · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact hPrev
                  | _ => exact hPrev
            by_cases hDv : (r.state kR).drinkStatus v = .drinking
            · obtain ⟨k1, hk1Gt, hTr1⟩ := hDrinkExits v kR hDv
              refine ⟨k1, by omega, fun j hj => ?_⟩
              rcases hPersistYield k1 (by omega) (Or.inr (by simp [hTr1])) j hj with hN | hND
              · exact Or.inl hN
              · exact Or.inr ⟨hND, hNotPrioV j (by omega)⟩
            · refine ⟨kR, le_rfl, fun j hj => ?_⟩
              rcases hPersistYield kR le_rfl (Or.inr hDv) j hj with hN | hND
              · exact Or.inl hN
              · exact Or.inr ⟨hND, hNotPrioV j (by omega)⟩
          obtain ⟨kND, hkNDGe, hYieldAll⟩ := hYieldFrom
          have hEnSB : ∀ j ≥ kND, (r.state j).holdsBottle v u = true ∧ (r.state j).holdsBottleReq v u = true ∧
              ((r.state j).needed v u = false ∨ ((r.state j).drinkStatus v ≠ .drinking ∧ ¬ dpPrec G (r.state j) v u)) :=
            fun j hj => ⟨(hVHoldAll j (by omega)).1, hRVAll j (by omega), hYieldAll j hj⟩
          obtain ⟨m, hmGe, hActM⟩ := r.fair_sendBottle v u kND hAdj' hEnSB
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | sendBottle =>
            have hW1 : countBottle .bottle ((r.state (m + 1)).bottleChan v u) > 0 := by
              rw [hS1]; simp [cb_app_self]
            have := hEverSent (m + 1) (by omega); omega
    -- Uniformly collect all needed bottles at `Kmax`, then `fair_enterDrinking` fires → contradiction!
    let fKb : Fin n → Nat := fun v =>
      if h : (r.state k).needed u v = true then Classical.choose (hGetBottle v h) else k
    let Kmax := max k (Finset.univ.sup fKb)
    have hEnDrink : ∀ m ≥ Kmax, (r.state m).drinkStatus u = .thirsty ∧
        ∀ v : Fin n, (r.state m).needed u v = true →
          (r.state m).holdsBottle u v = true ∧ ¬ ((r.state m).holdsBottleReq u v = true ∧ ¬ dpPrec G (r.state m) u v) := by
      intro m hm
      have hmk : k ≤ m := le_trans (le_max_left _ _) hm
      refine ⟨(hStayTE m hmk).1, fun v hNm => ?_⟩
      have hNk : (r.state k).needed u v = true := by rw [← (hStayTE m hmk).2.1]; exact hNm
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNk
      have hSpec := Classical.choose_spec (hGetBottle v hNk)
      have hLe : Classical.choose (hGetBottle v hNk) ≤ Kmax := by
        have h1 : fKb v ≤ Finset.univ.sup fKb := Finset.le_sup (f := fKb) (Finset.mem_univ v)
        have hEq : fKb v = Classical.choose (hGetBottle v hNk) := by simp [fKb, hNk]
        omega
      refine ⟨hBottlePersist v _ hNk hSpec.1 hSpec.2 m (le_trans hLe hm), ?_⟩
      intro ⟨_, hNoP⟩
      exact hNoP ⟨hAdj, Or.inl ⟨(hHoldsAllForks m hmk v hAdj).1, Or.inl (hStayTE m hmk).2.2⟩⟩
    obtain ⟨m, hmGe, hActM⟩ := r.fair_enterDrinking u Kmax hEnDrink
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | enterDrinking => exact hNeverD (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 4: Every `.eating` philosopher eventually exits `.eating` to `.thinking`!
  have hEatExits : ∀ (u : Fin n) (k : Nat), (r.state k).dineStatus u = .eating →
      ∃ k1 > k, (r.state k1).dineStatus u = .thinking := by
    intro u k hEk
    by_contra hNo; push Not at hNo
    have hStayE : ∀ m ≥ k, (r.state m).dineStatus u = .eating := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hEk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hEk
        · have hEm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterHungry x hTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | exitEating x _ _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | _ => exact hEm
    -- Since `enterThirsty` requires `dineStatus u = .thinking`, once `drinkStatus u ≠ .thirsty`,
    -- `drinkStatus u ≠ .thirsty` holds permanently while `u` stays `.eating`!
    have hNotThirstyPersist : ∀ m0 ≥ k, (r.state m0).drinkStatus u ≠ .thirsty →
        ∀ m ≥ m0, (r.state m).dineStatus u = .eating ∧ (r.state m).drinkStatus u ≠ .thirsty := by
      intro m0 hm0 hNT0 m hm
      refine ⟨hStayE m (le_trans hm0 hm), ?_⟩
      induction m with
      | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hNT0
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hNT0
        · have hNTm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ _ hDineTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hStayE m' (by omega)] at hDineTh; cases hDineTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | exitDrinking x _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | _ => exact hNTm
    have hExNT : ∃ m0 ≥ k, (r.state m0).drinkStatus u ≠ .thirsty := by
      by_cases hTk : (r.state k).drinkStatus u = .thirsty
      · obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks u k hEk hTk
        exact ⟨K, hKGe, by simp [hDK]⟩
      · exact ⟨k, le_rfl, hTk⟩
    obtain ⟨m0, hm0Ge, hNT0⟩ := hExNT
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitEating u m0 (hNotThirstyPersist m0 hm0Ge hNT0)
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitEating => exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 5: Any `.fork` message in `forkChan a b` is eventually delivered.
  have hForkDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countFork .fork ((r.state k).forkChan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsFork b a = true ∧ (r.state k1).forkClean b a = true := by
    intro a b k hAdj hIn
    have hHead : ∀ m, countFork .fork ((r.state m).forkChan a b) > 0 →
        ∃ rest, (r.state m).forkChan a b = .fork :: rest := by
      intro m hPos
      rcases (dpInv_reach (dpFairRun_reach r m)).fchan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countFork] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countFork] at hPos
      · exact ⟨[.forkReq], h3⟩
    have hEx : ∃ m ≥ k, r.act m = .recvFork a b := by
      by_contra hNo
      have hStay : ∀ m ≥ k, ∃ rest, (r.state m).forkChan a b = .fork :: rest := by
        intro m hm
        apply hHead
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨_, hH0⟩ := hHead m' hPm
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | sendForkReq x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_ne (show ForkMsg.fork ≠ ForkMsg.forkReq by decide), hPm]
              · simp [h1, hPm]
            | sendFork x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_self]
              · simp [h1, hPm]
            | recvFork x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
              · dsimp only; simp [h1, hPm]
            | recvForkReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
              · dsimp only; simp [h1, hPm]
            | _ => exact hPm
      exact hNo (r.fair_recvFork a b k hAdj hStay)
    obtain ⟨m, hmGe, hActM⟩ := hEx
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvFork => exact ⟨m + 1, by omega, by rw [hS1]; simp, by rw [hS1]; simp⟩
  -- Step 6: Clean-fork persistence and `hCleanOncePrec` for forever-hungry dining nodes (identical to Chandy–Misra dining!).
  have hCleanPersist : ∀ (u v : Fin n) (k0' k1 : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).dineStatus u = .hungry) → k0' ≤ k1 →
      (r.state k1).holdsFork u v = true → (r.state k1).forkClean u v = true →
      ∀ m ≥ k1, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k1 hAdj hHungU hk1 hF1 hC1 m hm
    induction m with
    | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hF1, hC1⟩
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact ⟨hF1, hC1⟩
      · obtain ⟨hFm, hCm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
        have hHu := hHungU m' (le_trans hk1 (Nat.lt_succ_iff.mp hLt))
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | sendFork x y _ _ _ hDirty _ =>
          by_cases h1 : u = x ∧ v = y
          · rcases h1 with ⟨rfl, rfl⟩; rw [hCm] at hDirty; cases hDirty
          · dsimp only; simp [h1, hFm, hCm]
        | recvFork x y _ _ _ =>
          dsimp only
          by_cases h1 : u = y ∧ v = x
          · simp [h1]
          · simp [h1, hFm, hCm]
        | exitEating x hEat _ =>
          by_cases hx : u = x
          · subst hx; rw [hHu] at hEat; cases hEat
          · dsimp only; simp [hx, hFm, hCm]
        | _ => exact ⟨hFm, hCm⟩
  have hCleanOncePrec : ∀ (u v : Fin n) (k0' k : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).dineStatus u = .hungry) → k0' ≤ k → dpPrec G (r.state k) u v →
      ∃ K ≥ k, ∀ m ≥ K, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k hAdj hHungU hk hPrec
    have hAdj' := G.symm u v ▸ hAdj
    rcases hPrec.2 with ⟨hFu, hCu⟩ | hWvu | ⟨hFv, hDv, _⟩
    · rcases hCu with hEu | hCleanU
      · rw [hHungU k hk] at hEu; cases hEu
      · exact ⟨k, le_rfl, hCleanPersist u v k0' k hAdj hHungU hk hFu hCleanU⟩
    · obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u k hAdj' hWvu
      exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
    · by_cases hEverSent : ∃ m ≥ k, countFork .fork ((r.state m).forkChan v u) > 0
      · obtain ⟨m, hmGe, hWm⟩ := hEverSent
        obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u m hAdj' hWm
        exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
      · push Not at hEverSent; exfalso
        have hVHoldDirty : ∀ m ≥ k, (r.state m).holdsFork v u = true ∧ (r.state m).forkClean v u = false := by
          intro m hm
          induction m with
          | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hFv, hDv⟩
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact ⟨hFv, hDv⟩
            · obtain ⟨hFm, hDm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | sendFork x y _ _ _ _ _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩
                  have hW1 : countFork .fork ((r.state (m' + 1)).forkChan v u) > 0 := by rw [hS1]; simp [cf_app_self]
                  have := hEverSent (m' + 1) (by omega); omega
                · dsimp only; simp [h1, hFm, hDm]
              | recvFork x y _ _ hC =>
                by_cases h1 : v = y ∧ u = x
                · rcases h1 with ⟨rfl, rfl⟩
                  have hSum := (dpInv_reach (dpFairRun_reach r m')).fork_sum u v hAdj
                  rw [hC, cf_cons_self] at hSum; simp [hFm] at hSum; omega
                · dsimp only; simp [h1, hFm, hDm]
              | exitEating x _ _ =>
                dsimp only
                by_cases hx : v = x
                · subst hx; simp [hFm]
                · simp [hx, hFm, hDm]
              | _ => exact ⟨hFm, hDm⟩
        have hUNoFork : ∀ m ≥ k, (r.state m).holdsFork u v = false ∧ countFork .fork ((r.state m).forkChan u v) = 0 := by
          intro m hm
          have hSum := (dpInv_reach (dpFairRun_reach r m)).fork_sum u v hAdj
          have hFm := (hVHoldDirty m hm).1
          simp [hFm] at hSum
          exact ⟨by cases h : (r.state m).holdsFork u v <;> simp [h] at hSum ⊢; omega, by omega⟩
        have hDeliverFReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ k →
            (∀ m ≥ m0, countFork .fork ((r.state m).forkChan a b) = 0) →
            countFork .forkReq ((r.state m0).forkChan a b) > 0 →
            ∃ m1 > m0, (r.state m1).holdsForkReq b a = true := by
          intro a b m0 hAab hm0 hNoFChan hReqPos
          have hHeadR : ∀ m ≥ m0, countFork .forkReq ((r.state m).forkChan a b) > 0 →
              ∃ rest, (r.state m).forkChan a b = .forkReq :: rest := by
            intro m hm hPos
            rcases (dpInv_reach (dpFairRun_reach r m)).fchan_shape a b hAab with h0 | h1 | h2 | h3
            · rw [h0] at hPos; simp [countFork] at hPos
            · rw [h1] at hPos; simp [countFork] at hPos
            · exact ⟨[], h2⟩
            · have hZ := hNoFChan m hm; rw [h3] at hZ; simp [countFork] at hZ
          have hEx : ∃ m ≥ m0, r.act m = .recvForkReq a b := by
            by_contra hNo
            have hStay : ∀ m ≥ m0, ∃ rest, (r.state m).forkChan a b = .forkReq :: rest := by
              intro m hm
              apply hHeadR m hm
              induction m with
              | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hReqPos
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hReqPos
                · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
                  obtain ⟨_, hH0⟩ := hHeadR m' (Nat.lt_succ_iff.mp hLt) hPm
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | sendForkReq x y _ _ _ _ =>
                    dsimp only
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_self]
                    · simp [h1, hPm]
                  | sendFork x y _ _ _ _ _ =>
                    dsimp only
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_ne (show ForkMsg.forkReq ≠ ForkMsg.fork by decide), hPm]
                    · simp [h1, hPm]
                  | recvFork x y _ _ hC =>
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                    · dsimp only; simp [h1, hPm]
                  | recvForkReq x y _ _ _ =>
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
                    · dsimp only; simp [h1, hPm]
                  | _ => exact hPm
            exact hNo (r.fair_recvForkReq a b m0 hAab hStay)
          obtain ⟨m, hmGe, hActM⟩ := hEx
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | recvForkReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
        have hFromReqAtU : ∀ m0 ≥ k, (r.state m0).holdsForkReq u v = true →
            ∃ kR ≥ k, (r.state kR).holdsForkReq v u = true := by
          intro m0 hm0 hRU0
          have hEx : ∃ m ≥ m0, r.act m = .sendForkReq u v := by
            by_contra hNo
            have hStay : ∀ m ≥ m0, (r.state m).dineStatus u = .hungry ∧
                (r.state m).holdsFork u v = false ∧ (r.state m).holdsForkReq u v = true := by
              intro m hm
              refine ⟨hHungU m (by omega), (hUNoFork m (by omega)).1, ?_⟩
              induction m with
              | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hRU0
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hRU0
                · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | sendForkReq x y _ _ _ _ =>
                    by_cases h1 : u = x ∧ v = y
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
                    · dsimp only; simp [h1, hRm]
                  | recvForkReq x y _ _ _ =>
                    dsimp only
                    by_cases h1 : u = y ∧ v = x
                    · simp [h1]
                    · simp [h1, hRm]
                  | _ => exact hRm
            exact hNo (r.fair_sendForkReq u v m0 hAdj hStay)
          obtain ⟨m, hmGe, hActM⟩ := hEx
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | sendForkReq =>
            have hPos1 : countFork .forkReq ((r.state (m + 1)).forkChan u v) > 0 := by rw [hS1]; simp [cf_app_self]
            obtain ⟨kR, hkRGt, hRV⟩ := hDeliverFReq u v (m + 1) hAdj (by omega)
              (fun j hj => (hUNoFork j (by omega)).2) hPos1
            exact ⟨kR, by omega, hRV⟩
        have hReqAtV : ∃ kR ≥ k, (r.state kR).holdsForkReq v u = true := by
          have hRSumK := (dpInv_reach (dpFairRun_reach r k)).freq_sum u v hAdj
          by_cases hRVk : (r.state k).holdsForkReq v u = true
          · exact ⟨k, le_rfl, hRVk⟩
          · by_cases hRUk : (r.state k).holdsForkReq u v = true
            · exact hFromReqAtU k le_rfl hRUk
            · by_cases hCuv : countFork .forkReq ((r.state k).forkChan u v) > 0
              · obtain ⟨kR, hkRGt, hRV⟩ := hDeliverFReq u v k hAdj le_rfl (fun j hj => (hUNoFork j hj).2) hCuv
                exact ⟨kR, by omega, hRV⟩
              · have hCvu : countFork .forkReq ((r.state k).forkChan v u) > 0 := by
                  simp [hRVk, hRUk] at hRSumK; omega
                obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverFReq v u k hAdj' le_rfl
                  (fun j hj => by have := hEverSent j hj; omega) hCvu
                exact hFromReqAtU m1 (by omega) hRU1
        obtain ⟨kR, hkRGe, hRVkR⟩ := hReqAtV
        have hReqAtVAll : ∀ m ≥ kR, (r.state m).holdsForkReq v u = true := by
          intro m hm
          induction m with
          | zero => have : kR = 0 := Nat.le_zero.mp hm; subst this; exact hRVkR
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hRVkR
            · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | sendForkReq x y _ _ hNoFx _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩; rw [(hVHoldDirty m' (by omega)).1] at hNoFx; cases hNoFx
                · dsimp only; simp [h1, hRm]
              | recvForkReq x y _ _ _ =>
                dsimp only
                by_cases h1 : v = y ∧ u = x
                · simp [h1]
                · simp [h1, hRm]
              | _ => exact hRm
        have hNotEatFrom : ∃ kNE ≥ kR, ∀ m ≥ kNE, (r.state m).dineStatus v ≠ .eating := by
          have hNotEatPersist : ∀ m0 ≥ kR, (r.state m0).dineStatus v ≠ .eating →
              ∀ m ≥ m0, (r.state m).dineStatus v ≠ .eating := by
            intro m0 hm0 hNE0 m hm
            induction m with
            | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hNE0
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hNE0
              · have hNEm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterHungry x _ _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | enterEating x _ hAllFx =>
                  by_cases hx : v = x
                  · subst hx; exact absurd ⟨(hVHoldDirty m' (by omega)).2, hReqAtVAll m' (by omega)⟩ (hAllFx u hAdj').2
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | exitEating x _ _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | _ => exact hNEm
          by_cases hEv : (r.state kR).dineStatus v = .eating
          · obtain ⟨k1, hk1Gt, hTh1⟩ := hEatExits v kR hEv
            exact ⟨k1, by omega, hNotEatPersist k1 (by omega) (by simp [hTh1])⟩
          · exact ⟨kR, le_rfl, hNotEatPersist kR le_rfl hEv⟩
        obtain ⟨kNE, hkNEGe, hNEAll⟩ := hNotEatFrom
        have hEnSF : ∀ m ≥ kNE, (r.state m).dineStatus v ≠ .eating ∧ (r.state m).holdsFork v u = true ∧
            (r.state m).forkClean v u = false ∧ (r.state m).holdsForkReq v u = true :=
          fun m hm => ⟨hNEAll m hm, (hVHoldDirty m (by omega)).1, (hVHoldDirty m (by omega)).2, hReqAtVAll m (by omega)⟩
        obtain ⟨m, hmGe, hActM⟩ := r.fair_sendFork v u kNE hAdj' hEnSF
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | sendFork =>
          have hW1 : countFork .fork ((r.state (m + 1)).forkChan v u) > 0 := by rw [hS1]; simp [cf_app_self]
          have := hEverSent (m + 1) (by omega); omega
  -- Step 7: Any node that is `.hungry` in the dining layer eventually enters `.eating` (same `S`-source argument as Chandy–Misra dining!).
  have hHungryEats : ∀ (u0 : Fin n) (kH : Nat), (r.state kH).dineStatus u0 = .hungry →
      ∃ K ≥ kH, (r.state K).dineStatus u0 = .eating := by
    intro u0 kH hH0
    by_contra hNeverE; push Not at hNeverE
    have hH0All : ∀ m ≥ kH, (r.state m).dineStatus u0 = .hungry := by
      intro m hm
      induction m with
      | zero => have : kH = 0 := Nat.le_zero.mp hm; subst this; exact hH0
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hH0
        · have hHm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterHungry x hTh _ =>
            by_cases hx : u0 = x
            · subst hx; rw [hHm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | enterEating x _ _ =>
            by_cases hx : u0 = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverE (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | exitEating x hEat _ =>
            by_cases hx : u0 = x
            · subst hx; rw [hHm] at hEat; cases hEat
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | _ => exact hHm
    let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => ∃ ku, ∀ m ≥ ku, (r.state m).dineStatus u = .hungry)
    have hu0S : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨kH, hH0All⟩⟩
    let fK : Fin n → Nat := fun u =>
      if h : ∃ ku, ∀ m ≥ ku, (r.state m).dineStatus u = .hungry then Classical.choose h else 0
    let K0 := Finset.univ.sup fK
    have hSAllHung : ∀ u ∈ S, ∀ m ≥ K0, (r.state m).dineStatus u = .hungry := by
      intro u huS m hm
      have hEx := (Finset.mem_filter.mp huS).2
      have hSpec := Classical.choose_spec hEx
      have hLe : Classical.choose hEx ≤ K0 := by
        have h1 : fK u ≤ K0 := Finset.le_sup (f := fK) (Finset.mem_univ u)
        have hEq : fK u = Classical.choose hEx := by simp [fK, hEx]
        omega
      exact hSpec m (le_trans hLe hm)
    obtain ⟨uStar, huStarS, huStarMin⟩ := dp_exists_source
      (dpInv_reach (dpFairRun_reach r K0)).prec_acyclic S ⟨u0, hu0S⟩
    have hGoodEdge : ∀ v : Fin n, G.adj uStar v = true →
        ∃ Kv ≥ K0, ∀ m ≥ Kv,
          (r.state m).holdsFork uStar v = true ∧
          ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsForkReq uStar v = true) := by
      intro v hAdj
      by_cases hvS : v ∈ S
      · have hPrec : dpPrec G (r.state K0) uStar v := by
          rcases dpPrec_total (dpInv_reach (dpFairRun_reach r K0)) hAdj with h1 | h2
          · exact h1
          · exact absurd h2 (huStarMin v hvS)
        obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 K0 hAdj (hSAllHung uStar huStarS) le_rfl hPrec
        refine ⟨Kv, hKvGe, fun m hm => ⟨(hCleanAll m hm).1, ?_⟩⟩
        intro ⟨hDirty, _⟩; rw [(hCleanAll m hm).2] at hDirty; cases hDirty
      · have hNotHungFor : ¬ ∃ kv, ∀ m ≥ kv, (r.state m).dineStatus v = .hungry := fun h =>
          hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hVisitThink : ∀ k, ∃ m ≥ k, (r.state m).dineStatus v = .thinking := by
          intro k
          have hNotAllH : ∃ m ≥ k, (r.state m).dineStatus v ≠ .hungry := by
            by_contra hAll; push Not at hAll; exact hNotHungFor ⟨k, hAll⟩
          obtain ⟨m, hmGe, hNH⟩ := hNotAllH
          cases hSt : (r.state m).dineStatus v with
          | thinking => exact ⟨m, hmGe, hSt⟩
          | hungry => exact absurd hSt hNH
          | eating => obtain ⟨m1, hm1Gt, hTh1⟩ := hEatExits v m hSt; exact ⟨m1, by omega, hTh1⟩
        by_cases hEverPrec : ∃ m ≥ K0, dpPrec G (r.state m) uStar v
        · obtain ⟨m, hmGe, hPm⟩ := hEverPrec
          obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 m hAdj (hSAllHung uStar huStarS) hmGe hPm
          refine ⟨Kv, le_trans hmGe hKvGe, fun j hj => ⟨(hCleanAll j hj).1, ?_⟩⟩
          intro ⟨hDirty, _⟩; rw [(hCleanAll j hj).2] at hDirty; cases hDirty
        · push Not at hEverPrec
          obtain ⟨m1, hm1Ge, hTh1⟩ := hVisitThink K0
          have hF1 : (r.state m1).holdsFork uStar v = true := by
            have hInv1 := dpInv_reach (dpFairRun_reach r m1)
            rcases dpPrec_total hInv1 hAdj with h1 | h2
            · exact absurd h1 (hEverPrec m1 hm1Ge)
            · rcases h2.2 with ⟨hFv, hCv⟩ | hWuv | ⟨hFu, _, _⟩
              · rcases hCv with hEv | hCleanV
                · rw [hTh1] at hEv; cases hEv
                · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFv, hCleanV⟩))
              · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuv))
              · exact hFu
          have hNeverSentUV : ∀ m ≥ m1, (r.state m).holdsFork uStar v = true := by
            intro m hm
            induction m with
            | zero => have : m1 = 0 := Nat.le_zero.mp hm; subst this; exact hF1
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hF1
              · have hFm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | sendFork x y _ _ _ _ _ =>
                  by_cases h1 : uStar = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countFork .fork ((r.state (m' + 1)).forkChan uStar v) > 0 := by rw [hS1]; simp [cf_app_self]
                    obtain ⟨kD, hkDGt, hFvD, _⟩ := hForkDeliver uStar v (m' + 1) hAdj hW1
                    obtain ⟨kT, hkTGe, hThT⟩ := hVisitThink kD
                    have hInvT := dpInv_reach (dpFairRun_reach r kT)
                    have hNoU : (r.state kD).holdsFork uStar v = false := by
                      have hSum := (dpInv_reach (dpFairRun_reach r kD)).fork_sum uStar v hAdj
                      simp [hFvD] at hSum
                      cases h : (r.state kD).holdsFork uStar v <;> simp [h] at hSum ⊢; omega
                    have hCleanIfHeld : ∀ j ≥ kD, (r.state j).holdsFork uStar v = true → (r.state j).forkClean uStar v = true := by
                      intro j hj
                      induction j with
                      | zero => have : kD = 0 := Nat.le_zero.mp hj; subst this; rw [hNoU]; intro h; cases h
                      | succ j' ihj =>
                        rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                        · rw [hNoU]; intro h; cases h
                        · intro hFj1
                          have hSj := r.step j'
                          generalize hActJ : r.act j' = aJ at hSj
                          generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                          cases hSj with
                          | sendFork x' y' _ _ _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = x' ∧ v = y'
                            · simp [h2] at hFj1
                            · simp [h2] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | recvFork x' y' _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = y' ∧ v = x'
                            · simp [h2]
                            · simp [h2] at hFj1 ⊢; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | exitEating x' hEat' _ =>
                            rw [hSJ1] at hFj1
                            by_cases hx' : uStar = x'
                            · subst hx'; rw [hSAllHung uStar huStarS j' (by omega)] at hEat'; cases hEat'
                            · dsimp only at hFj1 ⊢; simp [hx']; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                    rcases dpPrec_total hInvT hAdj with h1 | h2
                    · exact absurd h1 (hEverPrec kT (by omega))
                    · rcases h2.2 with ⟨hFvT, hCvT⟩ | hWuvT | ⟨hFuT, hDuT, _⟩
                      · rcases hCvT with hEvT | hCleanVT
                        · rw [hThT] at hEvT; cases hEvT
                        · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFvT, hCleanVT⟩))
                      · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuvT))
                      · have hCT := hCleanIfHeld kT hkTGe hFuT; rw [hCT] at hDuT; cases hDuT
                  · dsimp only; simp [h1, hFm]
                | recvFork x y _ _ _ =>
                  dsimp only
                  by_cases h1 : uStar = y ∧ v = x
                  · simp [h1]
                  · simp [h1, hFm]
                | _ => exact hFm
          refine ⟨m1, hm1Ge, fun m hm => ⟨hNeverSentUV m hm, ?_⟩⟩
          intro ⟨_, hRm⟩
          have hStayDR : ∀ j ≥ m, (r.state j).dineStatus uStar ≠ .eating ∧ (r.state j).holdsFork uStar v = true ∧
              (r.state j).forkClean uStar v = false ∧ (r.state j).holdsForkReq uStar v = true := by
            intro j hj
            refine ⟨by rw [hSAllHung uStar huStarS j (by omega)]; decide, hNeverSentUV j (le_trans hm hj), ?_, ?_⟩
            · have hNotC : (r.state j).forkClean uStar v ≠ true := fun hC =>
                hEverPrec j (by omega) ⟨hAdj, Or.inl ⟨hNeverSentUV j (le_trans hm hj), Or.inr hC⟩⟩
              exact Bool.eq_false_iff.mpr hNotC
            · induction j with
              | zero => have : m = 0 := Nat.le_zero.mp hj; subst this; exact hRm
              | succ j' ihj =>
                rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                · exact hRm
                · have hRj := ihj (Nat.lt_succ_iff.mp hLtJ)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | sendForkReq x' y' _ _ hNoFx _ =>
                    by_cases h1 : uStar = x' ∧ v = y'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hNeverSentUV j' (by omega)] at hNoFx; cases hNoFx
                    · dsimp only; simp [h1, hRj]
                  | recvForkReq x' y' _ _ _ =>
                    dsimp only
                    by_cases h1 : uStar = y' ∧ v = x'
                    · simp [h1]
                    · simp [h1, hRj]
                  | _ => exact hRj
          obtain ⟨j, hjGe, hActJ⟩ := r.fair_sendFork uStar v m hAdj hStayDR
          have hSj := r.step j
          generalize hSJ1 : r.state (j + 1) = sJ1 at hSj
          rw [hActJ] at hSj
          cases hSj with
          | sendFork =>
            have hF0 : (r.state (j + 1)).holdsFork uStar v = false := by rw [hSJ1]; simp
            have hF1' := hNeverSentUV (j + 1) (by omega); rw [hF0] at hF1'; cases hF1'
    let fKv : Fin n → Nat := fun v =>
      if h : G.adj uStar v = true then Classical.choose (hGoodEdge v h) else K0
    let Kmax := max K0 (Finset.univ.sup fKv)
    have hEnEat : ∀ m ≥ Kmax, (r.state m).dineStatus uStar = .hungry ∧
        ∀ v : Fin n, G.adj uStar v = true →
          (r.state m).holdsFork uStar v = true ∧ ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsForkReq uStar v = true) := by
      intro m hm
      refine ⟨hSAllHung uStar huStarS m (le_trans (le_max_left _ _) hm), fun v hAdj => ?_⟩
      have hSpec := Classical.choose_spec (hGoodEdge v hAdj)
      have hLe : Classical.choose (hGoodEdge v hAdj) ≤ Kmax := by
        have h1 : fKv v ≤ Finset.univ.sup fKv := Finset.le_sup (f := fKv) (Finset.mem_univ v)
        have hEq : fKv v = Classical.choose (hGoodEdge v hAdj) := by simp [fKv, hAdj]
        omega
      exact hSpec.2 m (le_trans hLe hm)
    obtain ⟨m, hmGe, hActM⟩ := r.fair_enterEating uStar Kmax hEnEat
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | enterEating =>
      have hE1 : (r.state (m + 1)).dineStatus uStar = .eating := by rw [hS1]; simp [Function.update]
      have hH1 : (r.state (m + 1)).dineStatus uStar = .hungry := hSAllHung uStar huStarS (m + 1) (by omega)
      rw [hH1] at hE1; cases hE1
  -- Step 8: Finish `dp_liveness` for `i0`!
  by_contra hNeverDrink; push Not at hNeverDrink
  have hStayThirsty : ∀ m ≥ k0, (r.state m).drinkStatus i0 = .thirsty := by
    intro m hm
    induction m with
    | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hThirsty0
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact hThirsty0
      · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | enterThirsty x _ hTr _ _ =>
          by_cases hx : i0 = x
          · subst hx; rw [hTm] at hTr; cases hTr
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | enterDrinking x _ _ =>
          by_cases hx : i0 = x
          · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverDrink (m' + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | exitDrinking x hDr =>
          by_cases hx : i0 = x
          · subst hx; rw [hTm] at hDr; cases hDr
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | _ => exact hTm
  cases hD0 : (r.state k0).dineStatus i0 with
  | eating =>
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 k0 hD0 hThirsty0
    exact hNeverDrink K hKGe hDK
  | hungry =>
    obtain ⟨kE, hkEGe, hEE⟩ := hHungryEats i0 k0 hD0
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 kE hEE (hStayThirsty kE hkEGe)
    exact hNeverDrink K (le_trans hkEGe hKGe) hDK
  | thinking =>
    have hExHung : ∃ kH ≥ k0, (r.state kH).dineStatus i0 = .hungry := by
      by_contra hNoH; push Not at hNoH
      have hStayTh : ∀ m ≥ k0, (r.state m).dineStatus i0 = .thinking ∧ (r.state m).drinkStatus i0 = .thirsty := by
        intro m hm
        refine ⟨?_, hStayThirsty m hm⟩
        induction m with
        | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hD0
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hD0
          · have hThm := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterHungry x _ _ =>
              by_cases hx : i0 = x
              · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNoH (m' + 1) (by omega))
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | enterEating x hH _ =>
              by_cases hx : i0 = x
              · subst hx; rw [hThm] at hH; cases hH
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | exitEating x hE _ =>
              by_cases hx : i0 = x
              · subst hx; rw [hThm] at hE; cases hE
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | _ => exact hThm
      obtain ⟨m, hmGe, hActM⟩ := r.fair_enterHungry i0 k0 hStayTh
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | enterHungry => exact hNoH (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
    obtain ⟨kH, hkHGe, hHH⟩ := hExHung
    obtain ⟨kE, hkEGe, hEE⟩ := hHungryEats i0 kH hHH
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 kE hEE (hStayThirsty kE (le_trans hkHGe hkEGe))
    exact hNeverDrink K (le_trans hkHGe (le_trans hkEGe hKGe)) hDK

end DistributedAlgorithms.NetworkResourceAllocation.NetworkDrinking
