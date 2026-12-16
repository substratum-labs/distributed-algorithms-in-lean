import Mathlib

/-!
# Chapter 20: Network Dining Philosophers — Chandy–Misra (1984)

Standalone Lean 4 formalization of **Lynch (1996) §§20.3–20.4**:
**Chandy & Misra (1984)** Hygienic Dining Philosophers over an arbitrary finite
undirected conflict graph `ConflictGraph n` with asynchronous FIFO point-to-point
channels.

## Formalized Results
1. `cm_fork_conservation`: on every conflict edge `{u, v}`, the total number of
   forks held by `u`, held by `v`, or in transit on `chan u v` / `chan v u` is
   always `1` (and likewise for the request token).
2. `cm_mutex_safety`: no two adjacent philosophers in `G` are simultaneously in
   `.eating`.
3. `cm_precedence_acyclic`: the hygienic precedence tournament `cmPrec G s` on
   `G` is strictly acyclic in every reachable configuration (no directed cycle
   `Relation.TransGen (cmPrec G s) u u`).
4. `cm_liveness`: in every weakly fair execution `CMFairRun G`, every hungry
   philosopher eventually enters `.eating` (starvation-freedom).
-/

namespace DistributedAlgorithms.NetworkResourceAllocation.NetworkDining

/-- Conflict graph on `Fin n`: symmetric, irreflexive adjacency relation. -/
structure ConflictGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ u : Fin n, adj u u = false

/-- Philosopher local status. -/
inductive PhilStatus where
  | thinking
  | hungry
  | eating
  deriving DecidableEq, Repr

/-- Messages on a FIFO channel between adjacent philosophers. -/
inductive CMMsg where
  | fork
  | req
  deriving DecidableEq, Repr

/-- Global configuration of Chandy–Misra (1984) Hygienic Dining Philosophers. -/
structure CMConfig (n : Nat) where
  status : Fin n → PhilStatus
  holdsFork : Fin n → Fin n → Bool
  forkClean : Fin n → Fin n → Bool
  holdsReq : Fin n → Fin n → Bool
  chan : Fin n → Fin n → List CMMsg

/-- Initial configuration: all philosophers `.thinking`; for every edge `{u, v}`
    with `u.1 < v.1`, `v` holds the fork dirty and `u` holds the request token;
    all channels are empty. -/
def cmInit {n : Nat} (G : ConflictGraph n) : CMConfig n where
  status _ := .thinking
  holdsFork u v := G.adj u v && decide (v.1 < u.1)
  forkClean _ _ := false
  holdsReq u v := G.adj u v && decide (u.1 < v.1)
  chan _ _ := []

/-- Actions of the Chandy–Misra hygienic dining philosophers protocol. -/
inductive CMAction (n : Nat) where
  | enterHungry (u : Fin n)
  | sendReq (u v : Fin n)
  | sendFork (u v : Fin n)
  | recvFork (u v : Fin n)
  | recvReq (u v : Fin n)
  | enterEating (u : Fin n)
  | exitEating (u : Fin n)

/-- Single-step transition relation of Chandy–Misra (1984). -/
inductive CMStep {n : Nat} (G : ConflictGraph n) :
    CMConfig n → CMAction n → CMConfig n → Prop where
  | enterHungry (s : CMConfig n) (u : Fin n) (hTh : s.status u = .thinking) :
      CMStep G s (.enterHungry u)
        { s with status := Function.update s.status u .hungry }
  | sendReq (s : CMConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hHung : s.status u = .hungry)
      (hNoF : s.holdsFork u v = false)
      (hReq : s.holdsReq u v = true) :
      CMStep G s (.sendReq u v)
        { s with
          holdsReq := fun a b => if a = u ∧ b = v then false else s.holdsReq a b
          chan := fun a b => if a = u ∧ b = v then s.chan a b ++ [.req] else s.chan a b }
  | sendFork (s : CMConfig n) (u v : Fin n)
      (hAdj : G.adj u v = true)
      (hNotEat : s.status u ≠ .eating)
      (hF : s.holdsFork u v = true)
      (hDirty : s.forkClean u v = false)
      (hReq : s.holdsReq u v = true) :
      CMStep G s (.sendFork u v)
        { s with
          holdsFork := fun a b => if a = u ∧ b = v then false else s.holdsFork a b
          chan := fun a b => if a = u ∧ b = v then s.chan a b ++ [.fork] else s.chan a b }
  | recvFork (s : CMConfig n) (u v : Fin n) (rest : List CMMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.chan u v = .fork :: rest) :
      CMStep G s (.recvFork u v)
        { s with
          holdsFork := fun a b => if a = v ∧ b = u then true else s.holdsFork a b
          forkClean := fun a b => if a = v ∧ b = u then true else s.forkClean a b
          chan := fun a b => if a = u ∧ b = v then rest else s.chan a b }
  | recvReq (s : CMConfig n) (u v : Fin n) (rest : List CMMsg)
      (hAdj : G.adj u v = true)
      (hChan : s.chan u v = .req :: rest) :
      CMStep G s (.recvReq u v)
        { s with
          holdsReq := fun a b => if a = v ∧ b = u then true else s.holdsReq a b
          chan := fun a b => if a = u ∧ b = v then rest else s.chan a b }
  | enterEating (s : CMConfig n) (u : Fin n)
      (hHung : s.status u = .hungry)
      (hAllF : ∀ v : Fin n, G.adj u v = true →
        s.holdsFork u v = true ∧ ¬ (s.forkClean u v = false ∧ s.holdsReq u v = true)) :
      CMStep G s (.enterEating u)
        { s with status := Function.update s.status u .eating }
  | exitEating (s : CMConfig n) (u : Fin n) (hEat : s.status u = .eating) :
      CMStep G s (.exitEating u)
        { s with
          status := Function.update s.status u .thinking
          forkClean := fun a b => if a = u then false else s.forkClean a b }

/-- Reachability from `cmInit G`. -/
def CMReach {n : Nat} (G : ConflictGraph n) (s : CMConfig n) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, CMStep G s1 a s2) (cmInit G) s

/-- Count occurrences of a message `m` in a FIFO channel list `l`. -/
def countMsg (m : CMMsg) (l : List CMMsg) : Nat :=
  l.count m

/-- Hygienic precedence relation `u ≺ v` (`u` has precedence over `v` on edge `{u, v}`):
    - `u` holds the fork and (`u` is eating OR the fork is clean), OR
    - the fork is in transit from `v` to `u` (clean), OR
    - `v` holds the fork dirty and `v` is NOT eating. -/
def cmPrec {n : Nat} (G : ConflictGraph n) (s : CMConfig n) (u v : Fin n) : Prop :=
  G.adj u v = true ∧
  ((s.holdsFork u v = true ∧ (s.status u = .eating ∨ s.forkClean u v = true)) ∨
   countMsg .fork (s.chan v u) > 0 ∨
   (s.holdsFork v u = true ∧ s.forkClean v u = false ∧ s.status v ≠ .eating))

private lemma adj_ne {n : Nat} (G : ConflictGraph n) {u v : Fin n} (h : G.adj u v = true) :
    u ≠ v := by
  intro hEq; subst hEq; rw [G.irrefl] at h; cases h

private lemma countMsg_nil (m : CMMsg) : countMsg m [] = 0 := rfl
private lemma countMsg_cons_self (m : CMMsg) (l : List CMMsg) :
    countMsg m (m :: l) = countMsg m l + 1 := by
  simp [countMsg]
private lemma countMsg_cons_ne {m m' : CMMsg} (h : m ≠ m') (l : List CMMsg) :
    countMsg m (m' :: l) = countMsg m l := by
  simp [countMsg, Ne.symm h]
private lemma countMsg_append_self (m : CMMsg) (l : List CMMsg) :
    countMsg m (l ++ [m]) = countMsg m l + 1 := by
  simp [countMsg, List.count_append]
private lemma countMsg_append_ne {m m' : CMMsg} (h : m ≠ m') (l : List CMMsg) :
    countMsg m (l ++ [m']) = countMsg m l := by
  simp [countMsg, List.count_append, Ne.symm h]

/-- Full inductive invariant of Chandy–Misra (1984). -/
structure CMInv {n : Nat} (G : ConflictGraph n) (s : CMConfig n) : Prop where
  fork_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsFork u v then 1 else 0) + (if s.holdsFork v u then 1 else 0) +
    countMsg .fork (s.chan u v) + countMsg .fork (s.chan v u) = 1
  req_sum : ∀ u v : Fin n, G.adj u v = true →
    (if s.holdsReq u v then 1 else 0) + (if s.holdsReq v u then 1 else 0) +
    countMsg .req (s.chan u v) + countMsg .req (s.chan v u) = 1
  chan_shape : ∀ u v : Fin n, G.adj u v = true →
    s.chan u v = [] ∨ s.chan u v = [.fork] ∨ s.chan u v = [.req] ∨ s.chan u v = [.fork, .req]
  eating_holds : ∀ u : Fin n, s.status u = .eating →
    ∀ v : Fin n, G.adj u v = true → s.holdsFork u v = true
  clean_not_thinking : ∀ u v : Fin n, G.adj u v = true →
    ((s.holdsFork u v = true ∧ s.forkClean u v = true) ∨ countMsg .fork (s.chan v u) > 0) →
    s.status u ≠ .thinking
  req_not_behind_fork : ∀ u v : Fin n, G.adj u v = true →
    (s.holdsReq u v = true ∨ countMsg .req (s.chan u v) > 0) →
    countMsg .fork (s.chan v u) = 0
  req_chan_no_fork : ∀ u v : Fin n, G.adj u v = true →
    countMsg .req (s.chan u v) > 0 → s.holdsFork u v = false
  req_active_not_thinking : ∀ u v : Fin n, G.adj u v = true →
    (countMsg .req (s.chan u v) > 0 ∨ (s.holdsReq v u = true ∧ s.holdsFork v u = true)) →
    s.status u ≠ .thinking
  prec_acyclic : ∀ u : Fin n, ¬ Relation.TransGen (cmPrec G s) u u

private lemma cmPrec_excl {n : Nat} {G : ConflictGraph n} {s : CMConfig n}
    (hInv : CMInv G s) {u v : Fin n} (huv : cmPrec G s u v) (hvu : cmPrec G s v u) : False := by
  have hAdj := huv.1
  have hSum := hInv.fork_sum u v hAdj
  rcases huv.2 with ⟨hFu, hCu⟩ | hWvu | ⟨hFv, hDv, hNEv⟩ <;>
  rcases hvu.2 with ⟨hFv2, hCv2⟩ | hWuv | ⟨hFu2, hDu2, hNEu⟩
  · simp [hFu, hFv2] at hSum; omega
  · simp [hFu] at hSum; omega
  · rcases hCu with hE | hC
    · exact hNEu hE
    · rw [hC] at hDu2; cases hDu2
  · simp [hFv2] at hSum; omega
  · omega
  · simp [hFu2] at hSum; omega
  · rcases hCv2 with hE | hC
    · exact hNEv hE
    · rw [hC] at hDv; cases hDv
  · simp [hFv] at hSum; omega
  · simp [hFv, hFu2] at hSum; omega

private lemma cmPrec_total {n : Nat} {G : ConflictGraph n} {s : CMConfig n}
    (hInv : CMInv G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    cmPrec G s u v ∨ cmPrec G s v u := by
  have hSum := hInv.fork_sum u v hAdj
  by_cases hFu : s.holdsFork u v = true
  · by_cases hEC : s.status u = .eating ∨ s.forkClean u v = true
    · exact Or.inl ⟨hAdj, Or.inl ⟨hFu, hEC⟩⟩
    · push Not at hEC
      exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inr (Or.inr ⟨hFu, Bool.eq_false_iff.mpr hEC.2, hEC.1⟩)⟩
  · by_cases hFv : s.holdsFork v u = true
    · by_cases hEC : s.status v = .eating ∨ s.forkClean v u = true
      · exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inl ⟨hFv, hEC⟩⟩
      · push Not at hEC
        exact Or.inl ⟨hAdj, Or.inr (Or.inr ⟨hFv, Bool.eq_false_iff.mpr hEC.2, hEC.1⟩)⟩
    · have hW : countMsg .fork (s.chan u v) > 0 ∨ countMsg .fork (s.chan v u) > 0 := by
        simp [hFu, hFv] at hSum; omega
      rcases hW with hWuv | hWvu
      · exact Or.inr ⟨G.symm u v ▸ hAdj, Or.inr (Or.inl hWuv)⟩
      · exact Or.inl ⟨hAdj, Or.inr (Or.inl hWvu)⟩

private lemma transGen_mono {α : Type*} {R1 R2 : α → α → Prop}
    (hImp : ∀ a b, R1 a b → R2 a b) {x y : α} (h : Relation.TransGen R1 x y) :
    Relation.TransGen R2 x y := by
  induction h with
  | single hab => exact Relation.TransGen.single (hImp _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hImp _ _ hbc)

private lemma acyclic_make_source {α : Type*} {R R' : α → α → Prop} {u : α}
    (hAcyc : ∀ x, ¬ Relation.TransGen R x x)
    (hNoIn : ∀ x, ¬ R' x u)
    (hOther : ∀ x y, x ≠ u → y ≠ u → R' x y → R x y) :
    ∀ x, ¬ Relation.TransGen R' x x := by
  have hAvoid : ∀ x y, Relation.TransGen R' x y → y ≠ u →
      (x = u → False) → Relation.TransGen R x y := by
    intro x y hP
    induction hP with
    | single hXY =>
      intro hy hx
      exact Relation.TransGen.single (hOther _ _ hx hy hXY)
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

private lemma acyclic_make_sink {α : Type*} {R R' : α → α → Prop} {u : α}
    (hAcyc : ∀ x, ¬ Relation.TransGen R x x)
    (hNoOut : ∀ y, ¬ R' u y)
    (hOther : ∀ x y, x ≠ u → y ≠ u → R' x y → R x y) :
    ∀ x, ¬ Relation.TransGen R' x x := by
  have hAvoid : ∀ x y, Relation.TransGen R' x y → x ≠ u → y ≠ u →
      Relation.TransGen R x y := by
    intro x y hP
    induction hP with
    | single hXY =>
      intro hx hy
      exact Relation.TransGen.single (hOther _ _ hx hy hXY)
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

private lemma cmInv_init {n : Nat} (G : ConflictGraph n) : CMInv G (cmInit G) where
  fork_sum u v hAdj := by
    have hne := adj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [cmInit, hAdj, hAdj', Bool.true_and, countMsg_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  req_sum u v hAdj := by
    have hne := adj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    simp only [cmInit, hAdj, hAdj', Bool.true_and, countMsg_nil]
    have hNeV : u.1 ≠ v.1 := fun h => hne (Fin.ext h)
    by_cases hLt : u.1 < v.1
    · have hNot : ¬ (v.1 < u.1) := by omega
      simp [hLt, hNot]
    · have hGt : v.1 < u.1 := by omega
      simp [hLt, hGt]
  chan_shape _ _ _ := Or.inl rfl
  eating_holds _ h := by simp [cmInit] at h
  clean_not_thinking _ _ _ h := by simp [cmInit, countMsg_nil] at h
  req_not_behind_fork _ _ _ _ := rfl
  req_chan_no_fork _ _ _ h := by simp [cmInit, countMsg_nil] at h
  req_active_not_thinking u v _ h := by
    simp [cmInit, countMsg_nil] at h
    omega
  prec_acyclic u hCycle := by
    have hInc : ∀ a b : Fin n, Relation.TransGen (cmPrec G (cmInit G)) a b → a.1 < b.1 := by
      intro a b hP
      induction hP with
      | single hAB =>
        rcases hAB.2 with ⟨_, hC⟩ | hW | ⟨hFv, _, _⟩
        · simp [cmInit] at hC
        · simp [cmInit, countMsg_nil] at hW
        · simp [cmInit] at hFv; exact hFv.2
      | tail _ hBC ih =>
        rcases hBC.2 with ⟨_, hC⟩ | hW | ⟨hFv, _, _⟩
        · simp [cmInit] at hC
        · simp [cmInit, countMsg_nil] at hW
        · simp [cmInit] at hFv; exact lt_trans ih hFv.2
    exact Nat.lt_irrefl u.1 (hInc u u hCycle)

private lemma cmInv_step {n : Nat} {G : ConflictGraph n} {s s' : CMConfig n} {a : CMAction n}
    (hInv : CMInv G s) (hStep : CMStep G s a s') : CMInv G s' := by
  cases hStep with
  | enterHungry u hTh =>
    have hPrecEq : ∀ x y, cmPrec G { s with status := Function.update s.status u .hungry } x y ↔
        cmPrec G s x y := by
      intro x y
      unfold cmPrec; dsimp only
      have hx : (Function.update s.status u .hungry x = .eating) ↔ (s.status x = .eating) := by
        by_cases h : x = u
        · subst h; simp [Function.update, hTh]
        · rw [Function.update_of_ne h]
      have hy : (Function.update s.status u .hungry y ≠ .eating) ↔ (s.status y ≠ .eating) := by
        by_cases h : y = u
        · subst h; simp [Function.update, hTh]
        · rw [Function.update_of_ne h]
      simp only [hx, hy]
    refine ⟨hInv.fork_sum, hInv.req_sum, hInv.chan_shape, ?_, ?_, hInv.req_not_behind_fork, hInv.req_chan_no_fork, ?_, ?_⟩
    · intro x hE v hAdj
      dsimp only at hE
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hE
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hAdj
    · intro x v hAdj hC
      dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hAdj hC
    · intro x v hAdj hR
      dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.req_active_not_thinking x v hAdj hR
    · intro x hCyc
      exact hInv.prec_acyclic x (transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | sendReq u v hAdj hHung hNoF hReq =>
    have hne := adj_ne G hAdj
    have hReqSumUV := hInv.req_sum u v hAdj
    have hReqNoInChan : countMsg .req (s.chan u v) = 0 := by simp [hReq] at hReqSumUV; omega
    have hPrecEq : ∀ x y, cmPrec G
        { s with
          holdsReq := fun a b => if a = u ∧ b = v then false else s.holdsReq a b
          chan := fun a b => if a = u ∧ b = v then s.chan a b ++ [.req] else s.chan a b } x y ↔
        cmPrec G s x y := by
      intro x y
      unfold cmPrec; dsimp only
      by_cases h : y = u ∧ x = v
      · rcases h with ⟨rfl, rfl⟩
        simp [countMsg_append_ne (show CMMsg.fork ≠ CMMsg.req by decide)]
      · simp [h]
    refine ⟨?_, ?_, ?_, hInv.eating_holds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      have hC1 : countMsg .fork (if x = u ∧ y = v then s.chan x y ++ [.req] else s.chan x y) =
          countMsg .fork (s.chan x y) := by
        split_ifs
        · exact countMsg_append_ne (by decide) _
        · rfl
      have hC2 : countMsg .fork (if y = u ∧ x = v then s.chan y x ++ [.req] else s.chan y x) =
          countMsg .fork (s.chan y x) := by
        split_ifs
        · exact countMsg_append_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.req_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hReq, countMsg_append_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1, hReq, countMsg_append_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.chan_shape x y hA with h0 | h1' | h2' | h3'
        · right; right; left; simp [h0]
        · right; right; right; simp [h1']
        · rw [h2'] at hReqNoInChan; simp [countMsg] at hReqNoInChan
        · rw [h3'] at hReqNoInChan; simp [countMsg] at hReqNoInChan
      · simp only [h1, ite_false]; exact hInv.chan_shape x y hA
    · intro x y hA hC; dsimp only at hC
      have hC' : (s.holdsFork x y = true ∧ s.forkClean x y = true) ∨ countMsg .fork (s.chan y x) > 0 := by
        rcases hC with h1 | h2
        · exact Or.inl h1
        · by_cases h : y = u ∧ x = v
          · rcases h with ⟨rfl, rfl⟩
            simp [countMsg_append_ne (show CMMsg.fork ≠ CMMsg.req by decide)] at h2
            exact Or.inr h2
          · simp [h] at h2; exact Or.inr h2
      exact hInv.clean_not_thinking x y hA hC'
    · intro x y hA hR; dsimp only at hR ⊢
      have hW : countMsg .fork (if y = u ∧ x = v then s.chan y x ++ [.req] else s.chan y x) =
          countMsg .fork (s.chan y x) := by
        split_ifs
        · exact countMsg_append_ne (by decide) _
        · rfl
      rw [hW]
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        exact hInv.req_not_behind_fork x y hA (Or.inl hReq)
      · rcases hR with hR1 | hR2
        · simp [h1] at hR1; exact hInv.req_not_behind_fork x y hA (Or.inl hR1)
        · simp [h1] at hR2; exact hInv.req_not_behind_fork x y hA (Or.inr hR2)
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact hNoF
      · simp [h1] at hR; exact hInv.req_chan_no_fork x y hA hR
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [hHung]
      · rcases hR with hR1 | ⟨hR2, hR3⟩
        · simp [h1] at hR1; exact hInv.req_active_not_thinking x y hA (Or.inl hR1)
        · by_cases h2 : y = u ∧ x = v
          · rcases h2 with ⟨rfl, rfl⟩; simp at hR2
          · simp [h2] at hR2; exact hInv.req_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | sendFork u v hAdj hNotEat hF hDirty hReq =>
    have hne := adj_ne G hAdj
    have hForkSumUV := hInv.fork_sum u v hAdj
    have hReqSumUV := hInv.req_sum u v hAdj
    have hNoForkChan : countMsg .fork (s.chan u v) = 0 := by simp [hF] at hForkSumUV; omega
    have hNoReqChan : countMsg .req (s.chan u v) = 0 := by simp [hReq] at hReqSumUV; omega
    have hChanEmpty : s.chan u v = [] := by
      rcases hInv.chan_shape u v hAdj with h0 | h1 | h2 | h3
      · exact h0
      · rw [h1] at hNoForkChan; simp [countMsg] at hNoForkChan
      · rw [h2] at hNoReqChan; simp [countMsg] at hNoReqChan
      · rw [h3] at hNoForkChan; simp [countMsg] at hNoForkChan
    have hNoReqVU : s.holdsReq v u = false ∧ countMsg .req (s.chan v u) = 0 := by
      simp [hReq] at hReqSumUV
      exact ⟨by cases h : s.holdsReq v u <;> simp [h] at hReqSumUV ⊢; omega, by omega⟩
    have hNoForkVU : s.holdsFork v u = false ∧ countMsg .fork (s.chan v u) = 0 := by
      simp [hF] at hForkSumUV
      exact ⟨by cases h : s.holdsFork v u <;> simp [h] at hForkSumUV ⊢; omega, by omega⟩
    have hPrecImp : ∀ x y, cmPrec G
        { s with
          holdsFork := fun a b => if a = u ∧ b = v then false else s.holdsFork a b
          chan := fun a b => if a = u ∧ b = v then s.chan a b ++ [.fork] else s.chan a b } x y →
        cmPrec G s x y := by
      intro x y hP
      unfold cmPrec at hP ⊢; dsimp only at hP ⊢
      refine ⟨hP.1, ?_⟩
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        rcases hP.2 with ⟨hF', _⟩ | hW' | ⟨hFv, _, _⟩
        · simp at hF'
        · have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
          simp [hNot2, hNoForkVU.2] at hW'
        · have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
          simp [hNot2, hNoForkVU.1] at hFv
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr ⟨hF, hDirty, hNotEat⟩)
        · rcases hP.2 with ⟨hF', hC'⟩ | hW' | ⟨hFv, hDv, hNEv⟩
          · simp [h1] at hF'; exact Or.inl ⟨hF', hC'⟩
          · simp [h2] at hW'; exact Or.inr (Or.inl hW')
          · simp [h2] at hFv; exact Or.inr (Or.inr ⟨hFv, hDv, hNEv⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        simp [hNot2, hF, countMsg_append_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          simp [h1, hF, countMsg_append_self] at hS ⊢; omega
        · simp [h1, h2, hS]
    · intro x y hA; dsimp only
      have hS := hInv.req_sum x y hA
      have hC1 : countMsg .req (if x = u ∧ y = v then s.chan x y ++ [.fork] else s.chan x y) =
          countMsg .req (s.chan x y) := by
        split_ifs
        · exact countMsg_append_ne (by decide) _
        · rfl
      have hC2 : countMsg .req (if y = u ∧ x = v then s.chan y x ++ [.fork] else s.chan y x) =
          countMsg .req (s.chan y x) := by
        split_ifs
        · exact countMsg_append_ne (by decide) _
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        right; left; simp [hChanEmpty]
      · simp only [h1, ite_false]; exact hInv.chan_shape x y hA
    · intro x hE y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd hE hNotEat
      · simp [h1, hInv.eating_holds x hE y hA]
    · intro x y hA hC; dsimp only at hC
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩
        exact hInv.req_active_not_thinking x y hA (Or.inr ⟨hReq, hF⟩)
      · rcases hC with ⟨hFx, hCx⟩ | hW
        · by_cases h2 : x = u ∧ y = v
          · rcases h2 with ⟨rfl, rfl⟩; simp at hFx
          · simp [h2] at hFx; exact hInv.clean_not_thinking x y hA (Or.inl ⟨hFx, hCx⟩)
        · simp [h1] at hW; exact hInv.clean_not_thinking x y hA (Or.inr hW)
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : s.holdsReq x y = true ∨ countMsg .req (s.chan x y) > 0 := by
        rcases hR with hR1 | hR2
        · exact Or.inl hR1
        · by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp [countMsg_append_ne (show CMMsg.req ≠ CMMsg.fork by decide)] at hR2
            exact Or.inr hR2
          · simp [h] at hR2; exact Or.inr hR2
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩
        rcases hOldR with hR1 | hR2
        · rw [hNoReqVU.1] at hR1; cases hR1
        · omega
      · simp [h1]; exact hInv.req_not_behind_fork x y hA hOldR
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : countMsg .req (s.chan x y) > 0 := by
        by_cases h : x = u ∧ y = v
        · rcases h with ⟨rfl, rfl⟩
          simp [countMsg_append_ne (show CMMsg.req ≠ CMMsg.fork by decide)] at hR
          exact hR
        · simp [h] at hR; exact hR
      by_cases h1 : x = u ∧ y = v
      · simp [h1]
      · simp [h1, hInv.req_chan_no_fork x y hA hOldR]
    · intro x y hA hR; dsimp only at hR
      rcases hR with hR1 | ⟨hR2, hR3⟩
      · have hOldR : countMsg .req (s.chan x y) > 0 := by
          by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp [countMsg_append_ne (show CMMsg.req ≠ CMMsg.fork by decide)] at hR1
            exact hR1
          · simp [h] at hR1; exact hR1
        exact hInv.req_active_not_thinking x y hA (Or.inl hOldR)
      · by_cases h1 : y = u ∧ x = v
        · rcases h1 with ⟨rfl, rfl⟩; simp at hR3
        · simp [h1] at hR3; exact hInv.req_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (transGen_mono hPrecImp hCyc)
  | recvFork u v rest hAdj hChan =>
    have hne := adj_ne G hAdj
    have hForkSumUV := hInv.fork_sum u v hAdj
    rw [hChan, countMsg_cons_self] at hForkSumUV
    have hRestNoFork : countMsg .fork rest = 0 := by omega
    have hNoF_u : s.holdsFork u v = false := by cases h : s.holdsFork u v <;> simp [h] at hForkSumUV ⊢; omega
    have hNoF_v : s.holdsFork v u = false := by cases h : s.holdsFork v u <;> simp [h] at hForkSumUV ⊢; omega
    have hNoF_vu : countMsg .fork (s.chan v u) = 0 := by omega
    have hPrecImp : ∀ x y, cmPrec G
        { s with
          holdsFork := fun a b => if a = v ∧ b = u then true else s.holdsFork a b
          forkClean := fun a b => if a = v ∧ b = u then true else s.forkClean a b
          chan := fun a b => if a = u ∧ b = v then rest else s.chan a b } x y →
        cmPrec G s x y := by
      intro x y hP
      unfold cmPrec at hP ⊢; dsimp only at hP ⊢
      refine ⟨hP.1, ?_⟩
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl (by rw [hChan, countMsg_cons_self]; omega))
      · by_cases h2 : y = v ∧ x = u
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot1 : ¬ (y = x ∧ x = y) := fun h => hne h.2
          rcases hP.2 with ⟨hFx, _⟩ | hW | ⟨_, hDv, _⟩
          · simp [h1, hNoF_u] at hFx
          · simp [hNot1, hNoF_vu] at hW
          · simp at hDv
        · rcases hP.2 with ⟨hFx, hCx⟩ | hW | ⟨hFy, hDy, hNEy⟩
          · simp [h1] at hFx hCx; exact Or.inl ⟨hFx, hCx⟩
          · have hNotC : ¬ (y = u ∧ x = v) := fun h => h1 ⟨h.2, h.1⟩
            simp [hNotC] at hW; exact Or.inr (Or.inl hW)
          · simp [h2] at hFy hDy; exact Or.inr (Or.inr ⟨hFy, hDy, hNEy⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoF_u, hNoF_v, hChan, countMsg_cons_self] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoF_u, hNoF_v, hChan, countMsg_cons_self] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      have hS := hInv.req_sum x y hA
      have hC1 : countMsg .req (if x = u ∧ y = v then rest else s.chan x y) = countMsg .req (s.chan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, countMsg_cons_ne (by decide)]
        · rfl
      have hC2 : countMsg .req (if y = u ∧ x = v then rest else s.chan y x) = countMsg .req (s.chan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, countMsg_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        rcases hInv.chan_shape x y hA with h0 | h1' | h2' | h3'
        · rw [h0] at hChan; cases hChan
        · rw [h1'] at hChan; cases hChan; exact Or.inl rfl
        · rw [h2'] at hChan; cases hChan
        · rw [h3'] at hChan; cases hChan; exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [h1, ite_false]; exact hInv.chan_shape x y hA
    · intro x hE y hA; dsimp only
      by_cases h1 : x = v ∧ y = u
      · simp [h1]
      · simp [h1, hInv.eating_holds x hE y hA]
    · intro x y hA hC; dsimp only at hC
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩
        exact hInv.clean_not_thinking x y hA (Or.inr (by rw [hChan, countMsg_cons_self]; omega))
      · rcases hC with ⟨hFx, hCx⟩ | hW
        · simp [h1] at hFx hCx; exact hInv.clean_not_thinking x y hA (Or.inl ⟨hFx, hCx⟩)
        · have hNotC : ¬ (y = u ∧ x = v) := fun h => h1 ⟨h.2, h.1⟩
          simp [hNotC] at hW; exact hInv.clean_not_thinking x y hA (Or.inr hW)
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : s.holdsReq x y = true ∨ countMsg .req (s.chan x y) > 0 := by
        rcases hR with hR1 | hR2
        · exact Or.inl hR1
        · by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, ite_true] at hR2
            exact Or.inr (by rw [hChan, countMsg_cons_ne (by decide)]; exact hR2)
          · simp [h] at hR2; exact Or.inr hR2
      by_cases h1 : y = u ∧ x = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [hRestNoFork]
      · simp [h1]; exact hInv.req_not_behind_fork x y hA hOldR
    · intro x y hA hR; dsimp only at hR ⊢
      have hOldR : countMsg .req (s.chan x y) > 0 := by
        by_cases h : x = u ∧ y = v
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ite_true] at hR
          rw [hChan, countMsg_cons_ne (by decide)]; exact hR
        · simp [h] at hR; exact hR
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩
        have hZero := hInv.req_not_behind_fork x y hA (Or.inr hOldR)
        rw [hChan, countMsg_cons_self] at hZero; omega
      · simp [h1, hInv.req_chan_no_fork x y hA hOldR]
    · intro x y hA hR; dsimp only at hR
      rcases hR with hR1 | ⟨hR2, hR3⟩
      · have hOldR : countMsg .req (s.chan x y) > 0 := by
          by_cases h : x = u ∧ y = v
          · rcases h with ⟨rfl, rfl⟩
            simp only [and_self, ite_true] at hR1
            rw [hChan, countMsg_cons_ne (by decide)]; exact hR1
          · simp [h] at hR1; exact hR1
        exact hInv.req_active_not_thinking x y hA (Or.inl hOldR)
      · by_cases h1 : y = v ∧ x = u
        · rcases h1 with ⟨rfl, rfl⟩
          -- `s.holdsReq v u = true` while `s.chan u v = .fork :: rest` contradicts `req_not_behind_fork`!
          have hZero := hInv.req_not_behind_fork y x (G.symm x y ▸ hA) (Or.inl hR2)
          rw [hChan, countMsg_cons_self] at hZero; omega
        · simp [h1] at hR3; exact hInv.req_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (transGen_mono hPrecImp hCyc)
  | recvReq u v rest hAdj hChan =>
    have hne := adj_ne G hAdj
    have hRestNil : rest = [] := by
      rcases hInv.chan_shape u v hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hChan; cases hChan
      · rw [h1] at hChan; cases hChan
      · rw [h2] at hChan; cases hChan; rfl
      · rw [h3] at hChan; cases hChan
    subst hRestNil
    have hReqSumUV := hInv.req_sum u v hAdj
    rw [hChan, countMsg_cons_self, countMsg_nil] at hReqSumUV
    have hNoReq_v : s.holdsReq v u = false := by cases h : s.holdsReq v u <;> simp [h] at hReqSumUV ⊢; omega
    have hPrecEq : ∀ x y, cmPrec G
        { s with
          holdsReq := fun a b => if a = v ∧ b = u then true else s.holdsReq a b
          chan := fun a b => if a = u ∧ b = v then [] else s.chan a b } x y ↔
        cmPrec G s x y := by
      intro x y
      unfold cmPrec; dsimp only
      by_cases h : y = u ∧ x = v
      · rcases h with ⟨rfl, rfl⟩
        simp [hChan, countMsg_cons_ne (show CMMsg.fork ≠ CMMsg.req by decide), countMsg_nil]
      · simp [h]
    refine ⟨?_, ?_, ?_, hInv.eating_holds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hA; dsimp only
      have hS := hInv.fork_sum x y hA
      have hC1 : countMsg .fork (if x = u ∧ y = v then [] else s.chan x y) = countMsg .fork (s.chan x y) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, countMsg_cons_ne (by decide)]
        · rfl
      have hC2 : countMsg .fork (if y = u ∧ x = v then [] else s.chan y x) = countMsg .fork (s.chan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, countMsg_cons_ne (by decide)]
        · rfl
      rw [hC1, hC2]; exact hS
    · intro x y hA; dsimp only
      have hS := hInv.req_sum x y hA
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        have hNot2 : ¬ (y = x ∧ x = y) := fun h => hne h.2
        have hNot3 : ¬ (x = y ∧ y = x) := fun h => hne h.1
        simp [hNot2, hNot3, hNoReq_v, hChan, countMsg_cons_self, countMsg_nil] at hS ⊢; omega
      · by_cases h2 : y = u ∧ x = v
        · rcases h2 with ⟨rfl, rfl⟩
          have hNot3 : ¬ (y = x ∧ x = y) := fun h => hne h.1
          simp [h1, hNot3, hNoReq_v, hChan, countMsg_cons_self, countMsg_nil] at hS ⊢; omega
        · have hNot3 : ¬ (x = v ∧ y = u) := fun h => h2 ⟨h.2, h.1⟩
          have hNot4 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [h1, h2, hNot3, hNot4, hS]
    · intro x y hA; dsimp only
      by_cases h1 : x = u ∧ y = v
      · simp [h1]
      · simp only [h1, ite_false]; exact hInv.chan_shape x y hA
    · intro x y hA hC; dsimp only at hC
      have hC' : (s.holdsFork x y = true ∧ s.forkClean x y = true) ∨ countMsg .fork (s.chan y x) > 0 := by
        rcases hC with h1 | h2
        · exact Or.inl h1
        · by_cases h : y = u ∧ x = v
          · rcases h with ⟨rfl, rfl⟩; simp [countMsg_nil] at h2
          · simp [h] at h2; exact Or.inr h2
      exact hInv.clean_not_thinking x y hA hC'
    · intro x y hA hR; dsimp only at hR ⊢
      have hW : countMsg .fork (if y = u ∧ x = v then [] else s.chan y x) = countMsg .fork (s.chan y x) := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; rw [hChan, countMsg_cons_ne (by decide)]
        · rfl
      rw [hW]
      by_cases h1 : x = v ∧ y = u
      · rcases h1 with ⟨rfl, rfl⟩
        rw [hChan, countMsg_cons_ne (by decide)]; rfl
      · rcases hR with hR1 | hR2
        · simp [h1] at hR1; exact hInv.req_not_behind_fork x y hA (Or.inl hR1)
        · by_cases h2 : x = u ∧ y = v
          · rcases h2 with ⟨rfl, rfl⟩; simp [countMsg_nil] at hR2
          · simp [h2] at hR2; exact hInv.req_not_behind_fork x y hA (Or.inr hR2)
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_nil] at hR
      · simp [h1] at hR; exact hInv.req_chan_no_fork x y hA hR
    · intro x y hA hR; dsimp only at hR
      by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨rfl, rfl⟩
        exact hInv.req_active_not_thinking x y hA (Or.inl (by rw [hChan, countMsg_cons_self]; omega))
      · rcases hR with hR1 | ⟨hR2, hR3⟩
        · simp [h1] at hR1; exact hInv.req_active_not_thinking x y hA (Or.inl hR1)
        · have hNot2 : ¬ (y = v ∧ x = u) := fun h => h1 ⟨h.2, h.1⟩
          simp [hNot2] at hR2; exact hInv.req_active_not_thinking x y hA (Or.inr ⟨hR2, hR3⟩)
    · intro x hCyc
      exact hInv.prec_acyclic x (transGen_mono (fun a b h => (hPrecEq a b).mp h) hCyc)
  | enterEating u hHung hAllF =>
    let s1 : CMConfig n := { s with status := Function.update s.status u .eating }
    have hNoIn : ∀ x : Fin n, ¬ cmPrec G s1 x u := by
      intro x hP
      have hAdj := G.symm x u ▸ hP.1
      have hFu := (hAllF x hAdj).1
      have hSum := hInv.fork_sum u x hAdj
      rcases hP.2 with ⟨hFx, _⟩ | hW | ⟨_, _, hNEu⟩
      · dsimp only [s1] at hFx; simp [hFu, hFx] at hSum; omega
      · dsimp only [s1] at hW; simp [hFu] at hSum; omega
      · exact hNEu (by simp [s1, Function.update])
    have hOther : ∀ x y : Fin n, x ≠ u → y ≠ u → cmPrec G s1 x y → cmPrec G s x y := by
      intro x y hx hy hP
      unfold cmPrec at hP ⊢; dsimp only [s1] at hP ⊢
      rw [Function.update_of_ne hx, Function.update_of_ne hy] at hP
      exact hP
    refine ⟨hInv.fork_sum, hInv.req_sum, hInv.chan_shape, ?_, ?_, hInv.req_not_behind_fork, hInv.req_chan_no_fork, ?_, ?_⟩
    · intro x hE v hAdj; dsimp only at hE
      by_cases hx : x = u
      · subst hx; exact (hAllF v hAdj).1
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hAdj
    · intro x v hAdj hC; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hAdj hC
    · intro x v hAdj hR; dsimp only
      by_cases hx : x = u
      · subst hx; simp [Function.update]
      · rw [Function.update_of_ne hx]; exact hInv.req_active_not_thinking x v hAdj hR
    · exact acyclic_make_source hInv.prec_acyclic hNoIn hOther
  | exitEating u hEat =>
    let s1 : CMConfig n :=
      { s with
        status := Function.update s.status u .thinking
        forkClean := fun a b => if a = u then false else s.forkClean a b }
    have hNoOut : ∀ y : Fin n, ¬ cmPrec G s1 u y := by
      intro y hP
      have hAdj := hP.1
      have hFu := hInv.eating_holds u hEat y hAdj
      have hSum := hInv.fork_sum u y hAdj
      rcases hP.2 with ⟨_, hCu⟩ | hW | ⟨hFy, _, _⟩
      · simp [s1, Function.update] at hCu
      · dsimp only [s1] at hW; simp [hFu] at hSum; omega
      · dsimp only [s1] at hFy; simp [hFu, hFy] at hSum; omega
    have hOther : ∀ x y : Fin n, x ≠ u → y ≠ u → cmPrec G s1 x y → cmPrec G s x y := by
      intro x y hx hy hP
      unfold cmPrec at hP ⊢; dsimp only [s1] at hP ⊢
      rw [Function.update_of_ne hx, Function.update_of_ne hy] at hP
      simp [hx, hy] at hP
      exact hP
    refine ⟨hInv.fork_sum, hInv.req_sum, hInv.chan_shape, ?_, ?_, hInv.req_not_behind_fork, hInv.req_chan_no_fork, ?_, ?_⟩
    · intro x hE v hAdj; dsimp only at hE
      by_cases hx : x = u
      · subst hx; simp [Function.update] at hE
      · rw [Function.update_of_ne hx] at hE; exact hInv.eating_holds x hE v hAdj
    · intro x v hAdj hC; dsimp only at hC ⊢
      by_cases hx : x = u
      · subst hx
        have hFu := hInv.eating_holds x hEat v hAdj
        have hSum := hInv.fork_sum x v hAdj
        rcases hC with ⟨_, hClean⟩ | hW
        · simp at hClean
        · simp [hFu] at hSum; omega
      · simp [hx] at hC
        rw [Function.update_of_ne hx]; exact hInv.clean_not_thinking x v hAdj hC
    · intro x v hAdj hR; dsimp only
      by_cases hx : x = u
      · subst hx
        have hFu := hInv.eating_holds x hEat v hAdj
        have hSum := hInv.fork_sum x v hAdj
        rcases hR with hR1 | ⟨_, hFv⟩
        · have hNoF := hInv.req_chan_no_fork x v hAdj hR1
          rw [hFu] at hNoF; cases hNoF
        · dsimp only at hFv; simp [hFu, hFv] at hSum; omega
      · rw [Function.update_of_ne hx]; exact hInv.req_active_not_thinking x v hAdj hR
    · exact acyclic_make_sink hInv.prec_acyclic hNoOut hOther

private lemma cmInv_reach {n : Nat} {G : ConflictGraph n} {s : CMConfig n}
    (hReach : CMReach G s) : CMInv G s := by
  induction hReach with
  | refl => exact cmInv_init G
  | tail _ hStep ih => obtain ⟨_, hS⟩ := hStep; exact cmInv_step ih hS

/-- **Chandy–Misra (1984) Fork & Request Token Conservation (Lynch §20.2.4)**:
    On every conflict edge `{u, v}`, the total count of forks (and separately of
    request tokens) held at endpoints or in transit on the channels equals `1`. -/
theorem cm_fork_conservation {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    ((if s.holdsFork u v then 1 else 0) + (if s.holdsFork v u then 1 else 0) +
      countMsg .fork (s.chan u v) + countMsg .fork (s.chan v u) = 1) ∧
    ((if s.holdsReq u v then 1 else 0) + (if s.holdsReq v u then 1 else 0) +
      countMsg .req (s.chan u v) + countMsg .req (s.chan v u) = 1) :=
  ⟨(cmInv_reach hReach).fork_sum u v hAdj, (cmInv_reach hReach).req_sum u v hAdj⟩

/-- **Chandy–Misra (1984) Mutual Exclusion Safety (Lynch §20.2.4)**:
    In every reachable configuration, no two adjacent philosophers eat simultaneously. -/
theorem cm_mutex_safety {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) {u v : Fin n} (hAdj : G.adj u v = true)
    (hu : s.status u = .eating) (hv : s.status v = .eating) : False := by
  have hInv := cmInv_reach hReach
  have hFu := hInv.eating_holds u hu v hAdj
  have hFv := hInv.eating_holds v hv u (G.symm u v ▸ hAdj)
  have hSum := hInv.fork_sum u v hAdj
  simp [hFu, hFv] at hSum; omega

/-- **Chandy–Misra (1984) Acyclic Precedence Graph Invariant (Lynch §20.2.4)**:
    In every reachable configuration, the hygienic precedence graph `cmPrec G s`
    has no directed cycle. -/
theorem cm_precedence_acyclic {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) (u : Fin n) :
    ¬ Relation.TransGen (cmPrec G s) u u :=
  (cmInv_reach hReach).prec_acyclic u

/-- Infinite weakly fair execution of Chandy–Misra (1984) Hygienic Dining Philosophers. -/
structure CMFairRun {n : Nat} (G : ConflictGraph n) where
  state : Nat → CMConfig n
  act : Nat → CMAction n
  init : state 0 = cmInit G
  step : ∀ k, CMStep G (state k) (act k) (state (k + 1))
  fair_sendReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).status u = .hungry ∧ (state m).holdsFork u v = false ∧ (state m).holdsReq u v = true) →
    ∃ m ≥ k, act m = .sendReq u v
  fair_sendFork : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, (state m).status u ≠ .eating ∧ (state m).holdsFork u v = true ∧
      (state m).forkClean u v = false ∧ (state m).holdsReq u v = true) →
    ∃ m ≥ k, act m = .sendFork u v
  fair_recvFork : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).chan u v = .fork :: rest) →
    ∃ m ≥ k, act m = .recvFork u v
  fair_recvReq : ∀ (u v : Fin n) (k : Nat), G.adj u v = true →
    (∀ m ≥ k, ∃ rest, (state m).chan u v = .req :: rest) →
    ∃ m ≥ k, act m = .recvReq u v
  fair_enterEating : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).status u = .hungry ∧
      ∀ v : Fin n, G.adj u v = true →
        (state m).holdsFork u v = true ∧ ¬ ((state m).forkClean u v = false ∧ (state m).holdsReq u v = true)) →
    ∃ m ≥ k, act m = .enterEating u
  fair_exitEating : ∀ (u : Fin n) (k : Nat),
    (∀ m ≥ k, (state m).status u = .eating) →
    ∃ m ≥ k, act m = .exitEating u

private lemma cmFairRun_reach {n : Nat} {G : ConflictGraph n} (r : CMFairRun G) (k : Nat) :
    CMReach G (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact Relation.ReflTransGen.refl
  | succ m ih => exact Relation.ReflTransGen.tail ih ⟨r.act m, r.step m⟩

/-- Every nonempty finite set under a strict acyclic relation has a source
    (a minimal element with no incoming edge from within the set). -/
private lemma exists_source_of_acyclic {α : Type*} [DecidableEq α] {R : α → α → Prop}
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

/-- **Chandy–Misra (1984) Starvation-Freedom / Liveness (Lynch §20.2.4)**:
    In every weakly fair execution `r`, every hungry philosopher eventually enters `.eating`. -/
theorem cm_liveness {n : Nat} (G : ConflictGraph n) (r : CMFairRun G)
    (i0 : Fin n) (k0 : Nat) (hHung0 : (r.state k0).status i0 = .hungry) :
    ∃ K ≥ k0, (r.state K).status i0 = .eating := by
  classical
  -- Helper 1: Any eating philosopher eventually exits to `.thinking`.
  have hEatExits : ∀ (u : Fin n) (k : Nat), (r.state k).status u = .eating →
      ∃ k1 > k, (r.state k1).status u = .thinking := by
    intro u k hEk
    by_contra hNo
    push Not at hNo
    have hStayE : ∀ m ≥ k, (r.state m).status u = .eating := by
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
          | enterHungry x hTh =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | sendReq _ _ _ _ _ _ => exact hEm
          | sendFork _ _ _ _ _ _ _ => exact hEm
          | recvFork _ _ _ _ _ => exact hEm
          | recvReq _ _ _ _ _ => exact hEm
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | exitEating x _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitEating u k hStayE
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitEating _ =>
      exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Helper 2: Any `.fork` message at head of `chan a b` is eventually delivered (`holdsFork b a = true ∧ forkClean b a = true`).
  have hForkDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countMsg .fork ((r.state k).chan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsFork b a = true ∧ (r.state k1).forkClean b a = true := by
    intro a b k hAdj hIn
    have hHeadOfPos : ∀ m, countMsg .fork ((r.state m).chan a b) > 0 →
        ∃ rest, (r.state m).chan a b = .fork :: rest := by
      intro m hPos
      rcases (cmInv_reach (cmFairRun_reach r m)).chan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countMsg] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countMsg] at hPos
      · exact ⟨[.req], h3⟩
    have hExRF : ∃ m ≥ k, r.act m = .recvFork a b := by
      by_contra hNoRF
      have hStayIn : ∀ m ≥ k, ∃ rest, (r.state m).chan a b = .fork :: rest := by
        intro m hm
        apply hHeadOfPos
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPosM := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨rest0, hHead0⟩ := hHeadOfPos m' hPosM
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterHungry _ _ => exact hPosM
            | sendReq x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_ne (show CMMsg.fork ≠ CMMsg.req by decide), hPosM]
              · simp [h1, hPosM]
            | sendFork x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_self]
              · simp [h1, hPosM]
            | recvFork x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRF
              · dsimp only; simp [h1, hPosM]
            | recvReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hHead0] at hC; cases hC
              · dsimp only; simp [h1, hPosM]
            | enterEating _ _ _ => exact hPosM
            | exitEating _ _ => exact hPosM
      exact hNoRF (r.fair_recvFork a b k hAdj hStayIn)
    obtain ⟨m, hmGe, hActM⟩ := hExRF
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvFork => exact ⟨m + 1, by omega, by rw [hS1]; simp, by rw [hS1]; simp⟩
  -- Helper 3: Once `u` stays `.hungry` forever from `k0'` and holds fork `(u, v)` CLEAN at `k1 ≥ k0'`,
  -- `u` holds fork `(u, v)` CLEAN forever after `k1`!
  have hCleanPersist : ∀ (u v : Fin n) (k0' k1 : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).status u = .hungry) →
      k0' ≤ k1 →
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
        | enterHungry _ _ => exact ⟨hFm, hCm⟩
        | sendReq _ _ _ _ _ _ => exact ⟨hFm, hCm⟩
        | sendFork x y _ _ _ hDirty _ =>
          by_cases h1 : u = x ∧ v = y
          · rcases h1 with ⟨rfl, rfl⟩; rw [hCm] at hDirty; cases hDirty
          · dsimp only; simp [h1, hFm, hCm]
        | recvFork x y _ _ _ =>
          dsimp only
          by_cases h1 : u = y ∧ v = x
          · simp [h1]
          · simp [h1, hFm, hCm]
        | recvReq _ _ _ _ _ => exact ⟨hFm, hCm⟩
        | enterEating _ _ _ => exact ⟨hFm, hCm⟩
        | exitEating x hEat =>
          by_cases hx : u = x
          · subst hx; rw [hHu] at hEat; cases hEat
          · dsimp only; simp [hx, hFm, hCm]
  -- Helper 4 (Core Chandy–Misra Lemma): If `u` stays `.hungry` forever from `k0'`, `G.adj u v = true`,
  -- and `cmPrec G (r.state k) u v` holds at some `k ≥ k0'`, then `u` eventually holds fork `(u, v)` CLEAN forever!
  have hCleanOncePrec : ∀ (u v : Fin n) (k0' k : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).status u = .hungry) →
      k0' ≤ k → cmPrec G (r.state k) u v →
      ∃ K ≥ k, ∀ m ≥ K, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k hAdj hHungU hk hPrec
    have hne := adj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    rcases hPrec.2 with ⟨hFu, hCu⟩ | hWvu | ⟨hFv, hDv, _⟩
    · rcases hCu with hEu | hCleanU
      · rw [hHungU k hk] at hEu; cases hEu
      · exact ⟨k, le_rfl, hCleanPersist u v k0' k hAdj hHungU hk hFu hCleanU⟩
    · obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u k hAdj' hWvu
      exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
    · -- `v` holds the fork DIRTY at step `k`!
      -- Either `v` eventually sends the fork to `u` (at which point `hForkDeliver` finishes!),
      -- OR `v` holds the fork DIRTY forever from `k` onward — which we refute via `req` delivery + `sendFork` fairness!
      by_cases hEverSent : ∃ m ≥ k, countMsg .fork ((r.state m).chan v u) > 0
      · obtain ⟨m, hmGe, hWm⟩ := hEverSent
        obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u m hAdj' hWm
        exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
      · push Not at hEverSent
        exfalso
        -- Since `v` never puts the fork on `chan v u`, `v` holds the fork DIRTY forever from `k` onward!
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
              | enterHungry _ _ => exact ⟨hFm, hDm⟩
              | sendReq _ _ _ _ _ _ => exact ⟨hFm, hDm⟩
              | sendFork x y _ _ _ _ _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩
                  have hW1 : countMsg .fork ((r.state (m' + 1)).chan v u) > 0 := by
                    rw [hS1]; simp [countMsg_append_self]
                  exact absurd hW1 (by have := hEverSent (m' + 1) (by omega); omega)
                · dsimp only; simp [h1, hFm, hDm]
              | recvFork x y _ _ hC =>
                by_cases h1 : v = y ∧ u = x
                · rcases h1 with ⟨rfl, rfl⟩
                  have hSum := (cmInv_reach (cmFairRun_reach r m')).fork_sum u v hAdj
                  rw [hC, countMsg_cons_self] at hSum; simp [hFm] at hSum; omega
                · dsimp only; simp [h1, hFm, hDm]
              | recvReq _ _ _ _ _ => exact ⟨hFm, hDm⟩
              | enterEating _ _ _ => exact ⟨hFm, hDm⟩
              | exitEating x _ =>
                dsimp only
                by_cases hx : v = x
                · subst hx; simp [hFm]
                · simp [hx, hFm, hDm]
        -- Also `u` does NOT hold the fork for any `m ≥ k`, and `chan u v` has no `.fork`!
        have hUNoFork : ∀ m ≥ k, (r.state m).holdsFork u v = false ∧ countMsg .fork ((r.state m).chan u v) = 0 := by
          intro m hm
          have hSum := (cmInv_reach (cmFairRun_reach r m)).fork_sum u v hAdj
          have hFm := (hVHoldDirty m hm).1
          simp [hFm] at hSum
          exact ⟨by cases h : (r.state m).holdsFork u v <;> simp [h] at hSum ⊢; omega, by omega⟩
        -- Step A: `holdsReq v u = true` must hold at some `kR ≥ k`!
        have hReqAtV : ∃ kR ≥ k, (r.state kR).holdsReq v u = true := by
          -- Sub-helper: if `countMsg .req (chan a b) > 0` at `m0 ≥ k` and `chan a b` has no `.fork`, `recvReq a b` fires!
          have hDeliverReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ k →
              (∀ m ≥ m0, countMsg .fork ((r.state m).chan a b) = 0) →
              countMsg .req ((r.state m0).chan a b) > 0 →
              ∃ m1 > m0, (r.state m1).holdsReq b a = true := by
            intro a b m0 hAab hm0 hNoFChan hReqPos
            have hHeadReq : ∀ m ≥ m0, countMsg .req ((r.state m).chan a b) > 0 →
                ∃ rest, (r.state m).chan a b = .req :: rest := by
              intro m hm hPos
              rcases (cmInv_reach (cmFairRun_reach r m)).chan_shape a b hAab with h0 | h1 | h2 | h3
              · rw [h0] at hPos; simp [countMsg] at hPos
              · rw [h1] at hPos; simp [countMsg] at hPos
              · exact ⟨[], h2⟩
              · have hZ := hNoFChan m hm; rw [h3] at hZ; simp [countMsg] at hZ
            have hExRR : ∃ m ≥ m0, r.act m = .recvReq a b := by
              by_contra hNoRR
              have hStayR : ∀ m ≥ m0, ∃ rest, (r.state m).chan a b = .req :: rest := by
                intro m hm
                apply hHeadReq m hm
                induction m with
                | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hReqPos
                | succ m' ihm =>
                  rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                  · exact hReqPos
                  · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
                    obtain ⟨rest0, hH0⟩ := hHeadReq m' (Nat.lt_succ_iff.mp hLt) hPm
                    have hSm := r.step m'
                    generalize hActM : r.act m' = aM at hSm
                    generalize hS1 : r.state (m' + 1) = s1 at hSm
                    cases hSm with
                    | enterHungry _ _ => exact hPm
                    | sendReq x y _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_self]
                      · simp [h1, hPm]
                    | sendFork x y _ _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_ne (show CMMsg.req ≠ CMMsg.fork by decide), hPm]
                      · simp [h1, hPm]
                    | recvFork x y _ _ hC =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                      · dsimp only; simp [h1, hPm]
                    | recvReq x y _ _ _ =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRR
                      · dsimp only; simp [h1, hPm]
                    | enterEating _ _ _ => exact hPm
                    | exitEating _ _ => exact hPm
              exact hNoRR (r.fair_recvReq a b m0 hAab hStayR)
            obtain ⟨m, hmGe, hActM⟩ := hExRR
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | recvReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
          -- Sub-helper: from `holdsReq u v = true` at `m0 ≥ k`, `u` sends `req` and `v` receives it!
          have hFromReqAtU : ∀ m0 ≥ k, (r.state m0).holdsReq u v = true →
              ∃ kR ≥ k, (r.state kR).holdsReq v u = true := by
            intro m0 hm0 hRU0
            have hExSR : ∃ m ≥ m0, r.act m = .sendReq u v := by
              by_contra hNoSR
              have hStayU : ∀ m ≥ m0, (r.state m).status u = .hungry ∧
                  (r.state m).holdsFork u v = false ∧ (r.state m).holdsReq u v = true := by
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
                    | enterHungry _ _ => exact hRm
                    | sendReq x y _ _ _ _ =>
                      by_cases h1 : u = x ∧ v = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoSR
                      · dsimp only; simp [h1, hRm]
                    | sendFork _ _ _ _ _ _ _ => exact hRm
                    | recvFork _ _ _ _ _ => exact hRm
                    | recvReq x y _ _ _ =>
                      dsimp only
                      by_cases h1 : u = y ∧ v = x
                      · simp [h1]
                      · simp [h1, hRm]
                    | enterEating _ _ _ => exact hRm
                    | exitEating _ _ => exact hRm
              exact hNoSR (r.fair_sendReq u v m0 hAdj hStayU)
            obtain ⟨m, hmGe, hActM⟩ := hExSR
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | sendReq =>
              have hPos1 : countMsg .req ((r.state (m + 1)).chan u v) > 0 := by
                rw [hS1]; simp [countMsg_append_self]
              obtain ⟨kR, hkRGt, hRV⟩ := hDeliverReq u v (m + 1) hAdj (by omega)
                (fun j hj => (hUNoFork j (by omega)).2) hPos1
              exact ⟨kR, by omega, hRV⟩
          have hRSumK := (cmInv_reach (cmFairRun_reach r k)).req_sum u v hAdj
          by_cases hRVk : (r.state k).holdsReq v u = true
          · exact ⟨k, le_rfl, hRVk⟩
          · by_cases hRUk : (r.state k).holdsReq u v = true
            · exact hFromReqAtU k le_rfl hRUk
            · by_cases hCuv : countMsg .req ((r.state k).chan u v) > 0
              · obtain ⟨kR, hkRGt, hRV⟩ := hDeliverReq u v k hAdj le_rfl
                  (fun j hj => (hUNoFork j hj).2) hCuv
                exact ⟨kR, by omega, hRV⟩
              · have hCvu : countMsg .req ((r.state k).chan v u) > 0 := by
                  simp [hRVk, hRUk] at hRSumK; omega
                obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverReq v u k hAdj' le_rfl
                  (fun j hj => by have := hEverSent j hj; omega) hCvu
                exact hFromReqAtU m1 (by omega) hRU1
        obtain ⟨kR, hkRGe, hRVkR⟩ := hReqAtV
        -- Since `v` holds the fork forever, `v` CANNOT `sendReq v u`, so `holdsReq v u = true` persists forever from `kR`!
        have hReqAtVAll : ∀ m ≥ kR, (r.state m).holdsReq v u = true := by
          intro m hm
          induction m with
          | zero => have : kR = 0 := Nat.le_zero.mp hm; subst this; exact hRVkR
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hRVkR
            · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
              have hFm := (hVHoldDirty m' (by omega)).1
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | enterHungry _ _ => exact hRm
              | sendReq x y _ _ hNoFx _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩; rw [hFm] at hNoFx; cases hNoFx
                · dsimp only; simp [h1, hRm]
              | sendFork _ _ _ _ _ _ _ => exact hRm
              | recvFork _ _ _ _ _ => exact hRm
              | recvReq x y _ _ _ =>
                dsimp only
                by_cases h1 : v = y ∧ u = x
                · simp [h1]
                · simp [h1, hRm]
              | enterEating _ _ _ => exact hRm
              | exitEating _ _ => exact hRm
        -- If `v` is eating at `kR`, it exits at some `kNE ≥ kR`; from `kNE` onward, `v` can NEVER enter `.eating`!
        have hNotEatFrom : ∃ kNE ≥ kR, ∀ m ≥ kNE, (r.state m).status v ≠ .eating := by
          have hNotEatPersist : ∀ m0 ≥ kR, (r.state m0).status v ≠ .eating →
              ∀ m ≥ m0, (r.state m).status v ≠ .eating := by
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
                | enterHungry x _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | sendReq _ _ _ _ _ _ => exact hNEm
                | sendFork _ _ _ _ _ _ _ => exact hNEm
                | recvFork _ _ _ _ _ => exact hNEm
                | recvReq _ _ _ _ _ => exact hNEm
                | enterEating x _ hAllFx =>
                  by_cases hx : v = x
                  · subst hx
                    have hNoDR := (hAllFx u hAdj').2
                    exact absurd ⟨(hVHoldDirty m' (by omega)).2, hReqAtVAll m' (by omega)⟩ hNoDR
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | exitEating x _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
          by_cases hEv : (r.state kR).status v = .eating
          · obtain ⟨k1, hk1Gt, hTh1⟩ := hEatExits v kR hEv
            exact ⟨k1, by omega, hNotEatPersist k1 (by omega) (by simp [hTh1])⟩
          · exact ⟨kR, le_rfl, hNotEatPersist kR le_rfl hEv⟩
        obtain ⟨kNE, hkNEGe, hNEAll⟩ := hNotEatFrom
        -- Now `sendFork v u` is continuously enabled from `kNE` onward → contradiction with `hEverSent`!
        have hEnSF : ∀ m ≥ kNE, (r.state m).status v ≠ .eating ∧ (r.state m).holdsFork v u = true ∧
            (r.state m).forkClean v u = false ∧ (r.state m).holdsReq v u = true :=
          fun m hm => ⟨hNEAll m hm, (hVHoldDirty m (by omega)).1, (hVHoldDirty m (by omega)).2, hReqAtVAll m (by omega)⟩
        obtain ⟨m, hmGe, hActM⟩ := r.fair_sendFork v u kNE hAdj' hEnSF
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | sendFork =>
          have hW1 : countMsg .fork ((r.state (m + 1)).chan v u) > 0 := by
            rw [hS1]; simp [countMsg_append_self]
          have hZ := hEverSent (m + 1) (by omega)
          omega
  -- Now prove `cm_liveness` by contradiction using the set `S` of forever-hungry philosophers!
  by_contra hNever0
  push Not at hNever0
  have hHung0All : ∀ m ≥ k0, (r.state m).status i0 = .hungry := by
    intro m hm
    induction m with
    | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hHung0
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact hHung0
      · have hHm := ihm (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | enterHungry x hTh =>
          by_cases hx : i0 = x
          · subst hx; rw [hHm] at hTh; cases hTh
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
        | sendReq _ _ _ _ _ _ => exact hHm
        | sendFork _ _ _ _ _ _ _ => exact hHm
        | recvFork _ _ _ _ _ => exact hHm
        | recvReq _ _ _ _ _ => exact hHm
        | enterEating x _ _ =>
          by_cases hx : i0 = x
          · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNever0 (m' + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
        | exitEating x hEat =>
          by_cases hx : i0 = x
          · subst hx; rw [hHm] at hEat; cases hEat
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
  let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => ∃ ku, ∀ m ≥ ku, (r.state m).status u = .hungry)
  have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k0, hHung0All⟩⟩
  -- Pick a uniform stabilization time `K0` after which EVERY `u ∈ S` is permanently `.hungry`!
  let fK : Fin n → Nat := fun u =>
    if h : ∃ ku, ∀ m ≥ ku, (r.state m).status u = .hungry then Classical.choose h else 0
  let K0 := Finset.univ.sup fK
  have hSAllHung : ∀ u ∈ S, ∀ m ≥ K0, (r.state m).status u = .hungry := by
    intro u huS m hm
    have hEx := (Finset.mem_filter.mp huS).2
    have hSpec := Classical.choose_spec hEx
    have hLe : Classical.choose hEx ≤ K0 := by
      have h1 : fK u ≤ K0 := Finset.le_sup (f := fK) (Finset.mem_univ u)
      have hEq : fK u = Classical.choose hEx := by simp [fK, hEx]
      omega
    exact hSpec m (le_trans hLe hm)
  -- Pick a source `uStar ∈ S` of the acyclic precedence graph `cmPrec G (r.state K0)` restricted to `S`!
  obtain ⟨uStar, huStarS, huStarMin⟩ := exists_source_of_acyclic
    (cmInv_reach (cmFairRun_reach r K0)).prec_acyclic S ⟨i0, hi0S⟩
  -- Every neighbor `v` of `uStar` eventually gives `uStar` the fork (either CLEAN forever, or DIRTY with `holdsReq = false` forever)!
  have hGoodEdge : ∀ v : Fin n, G.adj uStar v = true →
      ∃ Kv ≥ K0, ∀ m ≥ Kv,
        (r.state m).holdsFork uStar v = true ∧
        ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
    intro v hAdj
    by_cases hvS : v ∈ S
    · -- `v ∈ S`: since `uStar` is a source in `S` at `K0`, `¬ cmPrec G (r.state K0) v uStar`, so `cmPrec G (r.state K0) uStar v`!
      have hPrec : cmPrec G (r.state K0) uStar v := by
        rcases cmPrec_total (cmInv_reach (cmFairRun_reach r K0)) hAdj with h1 | h2
        · exact h1
        · exact absurd h2 (huStarMin v hvS)
      obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 K0 hAdj (hSAllHung uStar huStarS) le_rfl hPrec
      refine ⟨Kv, hKvGe, fun m hm => ⟨(hCleanAll m hm).1, ?_⟩⟩
      intro ⟨hDirty, _⟩
      rw [(hCleanAll m hm).2] at hDirty; cases hDirty
    · -- `v ∉ S`: `v` does NOT stay `.hungry` forever, and cannot stay `.eating` forever, so `v` visits `.thinking` at some `m1 ≥ K0`!
      have hNotHungFor : ¬ ∃ kv, ∀ m ≥ kv, (r.state m).status v = .hungry := by
        intro h; exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hVisitThink : ∀ k, ∃ m ≥ k, (r.state m).status v = .thinking := by
        intro k
        have hNotAllH : ∃ m ≥ k, (r.state m).status v ≠ .hungry := by
          by_contra hAll
          push Not at hAll
          exact hNotHungFor ⟨k, hAll⟩
        obtain ⟨m, hmGe, hNH⟩ := hNotAllH
        cases hSt : (r.state m).status v with
        | thinking => exact ⟨m, hmGe, hSt⟩
        | hungry => exact absurd hSt hNH
        | eating =>
          obtain ⟨m1, hm1Gt, hTh1⟩ := hEatExits v m hSt
          exact ⟨m1, by omega, hTh1⟩
      -- If at ANY `m ≥ K0`, `cmPrec G (r.state m) uStar v` holds, `hCleanOncePrec` finishes immediately!
      by_cases hEverPrec : ∃ m ≥ K0, cmPrec G (r.state m) uStar v
      · obtain ⟨m, hmGe, hPm⟩ := hEverPrec
        obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 m hAdj (hSAllHung uStar huStarS) hmGe hPm
        refine ⟨Kv, le_trans hmGe hKvGe, fun j hj => ⟨(hCleanAll j hj).1, ?_⟩⟩
        intro ⟨hDirty, _⟩
        rw [(hCleanAll j hj).2] at hDirty; cases hDirty
      · -- Otherwise, for EVERY `m ≥ K0`, `¬ cmPrec G (r.state m) uStar v`!
        -- At any step `m1 ≥ K0` where `v` is `.thinking`, `v` CANNOT hold the fork clean, CANNOT have fork in transit to `v`,
        -- and CANNOT hold the fork dirty (since that would give `cmPrec uStar v`!).
        -- Hence `uStar` holds the fork DIRTY at `m1`, and if `uStar` EVER has `holdsReq uStar v = true` at any `m2 ≥ m1`,
        -- then `sendFork uStar v` is enabled (or `uStar` sends it) → `v` receives it → `v` visits `.thinking` again → `cmPrec uStar v`!
        push Not at hEverPrec
        obtain ⟨m1, hm1Ge, hTh1⟩ := hVisitThink K0
        have hHoldDirtyNoReq : ∀ m ≥ m1, (r.state m).holdsFork uStar v = true ∧
            ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
          -- First show: at `m1`, `uStar` holds the fork dirty!
          have hF1 : (r.state m1).holdsFork uStar v = true := by
            have hInv1 := cmInv_reach (cmFairRun_reach r m1)
            rcases cmPrec_total hInv1 hAdj with h1 | h2
            · exact absurd h1 (hEverPrec m1 hm1Ge)
            · rcases h2.2 with ⟨hFv, hCv⟩ | hWuv | ⟨hFu, _, _⟩
              · rcases hCv with hEv | hCleanV
                · rw [hTh1] at hEv; cases hEv
                · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFv, hCleanV⟩))
              · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuv))
              · exact hFu
          -- Could `uStar` EVER send the fork to `v` at some `m ≥ m1`?
          -- If so, `v` gets the fork; then `v` later visits `.thinking` at `m2 > m`, where `v` either holds it dirty (`cmPrec uStar v`!) or `uStar` got it clean (`cmPrec uStar v`!) — contradiction!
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
                | enterHungry _ _ => exact hFm
                | sendReq _ _ _ _ _ _ => exact hFm
                | sendFork x y _ _ _ _ _ =>
                  by_cases h1 : uStar = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countMsg .fork ((r.state (m' + 1)).chan uStar v) > 0 := by
                      rw [hS1]; simp [countMsg_append_self]
                    obtain ⟨kD, hkDGt, hFvD, _⟩ := hForkDeliver uStar v (m' + 1) hAdj hW1
                    -- After `kD`, `v` eventually visits `.thinking` at some `kT ≥ kD`!
                    obtain ⟨kT, hkTGe, hThT⟩ := hVisitThink kD
                    have hInvT := cmInv_reach (cmFairRun_reach r kT)
                    -- At `kT`, `v` is `.thinking`, so `v` cannot hold clean fork or have fork in transit to `v`.
                    -- And `uStar` cannot hold fork dirty unless `uStar` got it back (which makes it CLEAN!).
                    -- Wait: `uStar` stays `.hungry` forever from `K0`, so after `kD` (where `uStar` did NOT hold fork),
                    -- the ONLY way `uStar` can get the fork back is via `recvFork v uStar`, which makes `forkClean uStar v = true` (`cmPrec uStar v`)!
                    have hNoU : (r.state kD).holdsFork uStar v = false := by
                      have hSum := (cmInv_reach (cmFairRun_reach r kD)).fork_sum uStar v hAdj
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
                          | enterHungry _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | sendReq _ _ _ _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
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
                          | recvReq _ _ _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | enterEating _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | exitEating x' hEat' =>
                            rw [hSJ1] at hFj1
                            by_cases hx' : uStar = x'
                            · subst hx'; rw [hSAllHung uStar huStarS j' (by omega)] at hEat'; cases hEat'
                            · dsimp only at hFj1 ⊢; simp [hx']; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                    rcases cmPrec_total hInvT hAdj with h1 | h2
                    · exact absurd h1 (hEverPrec kT (by omega))
                    · rcases h2.2 with ⟨hFvT, hCvT⟩ | hWuvT | ⟨hFuT, hDuT, _⟩
                      · rcases hCvT with hEvT | hCleanVT
                        · rw [hThT] at hEvT; cases hEvT
                        · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFvT, hCleanVT⟩))
                      · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuvT))
                      · have hCT := hCleanIfHeld kT hkTGe hFuT
                        rw [hCT] at hDuT; cases hDuT
                  · dsimp only; simp [h1, hFm]
                | recvFork x y _ _ _ =>
                  dsimp only
                  by_cases h1 : uStar = y ∧ v = x
                  · simp [h1]
                  · simp [h1, hFm]
                | recvReq _ _ _ _ _ => exact hFm
                | enterEating _ _ _ => exact hFm
                | exitEating _ _ => exact hFm
          -- Now: could `(r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true` hold at any `m ≥ m1`?
          -- If so, since `uStar` never sends the fork, `holdsReq uStar v = true` and `forkClean uStar v = false` persist forever,
          -- so `fair_sendFork uStar v` fires, contradicting `hNeverSentUV`!
          intro m hm
          refine ⟨hNeverSentUV m hm, ?_⟩
          intro ⟨hDm, hRm⟩
          have hStayDR : ∀ j ≥ m, (r.state j).status uStar ≠ .eating ∧ (r.state j).holdsFork uStar v = true ∧
              (r.state j).forkClean uStar v = false ∧ (r.state j).holdsReq uStar v = true := by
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
                  have hFj := hNeverSentUV j' (by omega)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | enterHungry _ _ => exact hRj
                  | sendReq x' y' _ _ hNoFx _ =>
                    by_cases h1 : uStar = x' ∧ v = y'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hFj] at hNoFx; cases hNoFx
                    · dsimp only; simp [h1, hRj]
                  | sendFork _ _ _ _ _ _ _ => exact hRj
                  | recvFork _ _ _ _ _ => exact hRj
                  | recvReq x' y' _ _ _ =>
                    dsimp only
                    by_cases h1 : uStar = y' ∧ v = x'
                    · simp [h1]
                    · simp [h1, hRj]
                  | enterEating _ _ _ => exact hRj
                  | exitEating _ _ => exact hRj
          obtain ⟨j, hjGe, hActJ⟩ := r.fair_sendFork uStar v m hAdj hStayDR
          have hSj := r.step j
          generalize hSJ1 : r.state (j + 1) = sJ1 at hSj
          rw [hActJ] at hSj
          cases hSj with
          | sendFork =>
            have hF0 : (r.state (j + 1)).holdsFork uStar v = false := by rw [hSJ1]; simp
            have hF1' := hNeverSentUV (j + 1) (by omega)
            rw [hF0] at hF1'; cases hF1'
        exact ⟨m1, hm1Ge, hHoldDirtyNoReq⟩
  -- Take the uniform maximum `Kmax` across all neighbors `v` of `uStar`!
  let fKv : Fin n → Nat := fun v =>
    if h : G.adj uStar v = true then Classical.choose (hGoodEdge v h) else K0
  let Kmax := max K0 (Finset.univ.sup fKv)
  have hEnEat : ∀ m ≥ Kmax, (r.state m).status uStar = .hungry ∧
      ∀ v : Fin n, G.adj uStar v = true →
        (r.state m).holdsFork uStar v = true ∧ ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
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
    have hE1 : (r.state (m + 1)).status uStar = .eating := by rw [hS1]; simp [Function.update]
    have hH1 : (r.state (m + 1)).status uStar = .hungry := hSAllHung uStar huStarS (m + 1) (by omega)
    rw [hH1] at hE1; cases hE1

end DistributedAlgorithms.NetworkResourceAllocation.NetworkDining
