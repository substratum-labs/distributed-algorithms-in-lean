import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint

/-!
# Chapter 18 — §§18.1–18.2a Logical Time, Causal Reordering & Lamport Clocks

Formalizes the foundational logical-time theory for asynchronous point-to-point FIFO networks
(Lamport 1978; Lynch 1996, Chapter 18 §§18.1–18.2):

1. **Finite Network Executions & Happened-Before (`FinExec`, `HBStep`, `HB`)**:
   - Every `PointToPoint.Action` has a unique owning node `owner G a`.
   - Along any finite execution `ex : FinExec P` of `PointToPoint.network P`, FIFO channels match
     each `k`-th receive on edge `e` uniquely with the `k`-th send on `e` (`fifo_matching_send`).
   - `HB G ex.acts` is the transitive closure of same-process program order and FIFO send-before-receive
     (`hb_lt`, strict partial order).
2. **Causal Reordering Theorem (Lynch Theorem 18.1, `causal_reordering_valid_execution`)**:
   - Any permutation `σ : Equiv.Perm (Fin ex.acts.length)` respecting `HB G ex.acts` reorders `ex`
     into a valid execution of `PointToPoint.network P` from the exact same initial configuration,
     with identical per-node local action sequences, identical per-edge send/receive sequences,
     and identical final global configuration.
   - Corollary (`logical_time_sorting_valid_execution`): sorting `ex` by any strict logical-time
     function `ltime : Fin ex.acts.length → α` (into any `LinearOrder α`) extending `HB` produces a
     valid causally equivalent execution.
3. **Lamport Logical Clock Transformer (`lamportEndpoints`, `lamportNetwork`)**:
   - Wraps any `P : PointToPoint.Endpoints G State M Input Output Local` with scalar clocks
     `clock : Nat` and timestamped messages `Nat × M`.
   - Proves `lamport_clock_projects_to_base`, `lamport_clock_monotone`,
     `lamport_clock_respects_hb` (`HB → eventTS i < eventTS j`), and
     `lamport_total_order_reordering` (sorting by `(eventTS, owner)` yields a valid causally
     equivalent execution).
-/

namespace DistributedAlgorithms.LogicalTime.LamportClocks

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint

section Core

variable {Node Edge M Input Output Local : Type}

/-- Every `PointToPoint.Action` occurs at a unique owning process. -/
def owner (G : Topology Node Edge) : Action Node Edge M Input Output Local → Node
  | .invoke i _ => i
  | .respond i _ => i
  | .stop i => i
  | .internal i _ => i
  | .send e _ => G.source e
  | .receive e _ => G.target e

/-- Number of `.send e _` events in `acts` at indices strictly before `idx`. -/
def sendRank [DecidableEq Edge] (e : Edge)
    (acts : List (Action Node Edge M Input Output Local)) (idx : Nat) : Nat :=
  ((acts.take idx).filter (fun a => match a with | .send e' _ => decide (e' = e) | _ => false)).length

/-- Number of `.receive e _` events in `acts` at indices strictly before `idx`. -/
def recvRank [DecidableEq Edge] (e : Edge)
    (acts : List (Action Node Edge M Input Output Local)) (idx : Nat) : Nat :=
  ((acts.take idx).filter (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false)).length

/-- List of messages sent on edge `e` in `acts`. -/
def edgeSends [DecidableEq Edge] (e : Edge)
    (acts : List (Action Node Edge M Input Output Local)) : List M :=
  acts.filterMap fun a => match a with | .send e' m => if e' = e then some m else none | _ => none

/-- List of messages received on edge `e` in `acts`. -/
def edgeRecvs [DecidableEq Edge] (e : Edge)
    (acts : List (Action Node Edge M Input Output Local)) : List M :=
  acts.filterMap fun a => match a with | .receive e' m => if e' = e then some m else none | _ => none

/-- Local sequence of actions participating at node `u` in `acts`. -/
def nodeActs [DecidableEq Node] (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) :
    List (Action Node Edge M Input Output Local) :=
  acts.filter fun a => decide (owner G a = u)

/-- One-step causal edge: either same-process program order (`i < j` and same `owner`),
or FIFO matching send-before-receive on some edge `e`. -/
def HBStep [DecidableEq Edge] (G : Topology Node Edge)
    (acts : List (Action Node Edge M Input Output Local))
    (i j : Fin acts.length) : Prop :=
  (i.1 < j.1 ∧ owner G acts[i.1] = owner G acts[j.1]) ∨
  (i.1 < j.1 ∧ ∃ (e : Edge) (ms mr : M),
    acts[i.1] = .send e ms ∧ acts[j.1] = .receive e mr ∧
    sendRank e acts i.1 = recvRank e acts j.1)

/-- Happened-before relation `HB G acts`: transitive closure of `HBStep`. -/
def HB [DecidableEq Edge] (G : Topology Node Edge)
    (acts : List (Action Node Edge M Input Output Local)) :
    Fin acts.length → Fin acts.length → Prop :=
  Relation.TransGen (HBStep G acts)

lemma hbStep_lt [DecidableEq Edge] {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {i j : Fin acts.length} (h : HBStep G acts i j) : i.1 < j.1 := by
  rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact hlt

/-- Happened-before strictly respects execution index order. -/
theorem hb_lt [DecidableEq Edge] {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {i j : Fin acts.length} (h : HB G acts i j) : i.1 < j.1 := by
  induction h with
  | single h1 => exact hbStep_lt h1
  | tail _ h2 ih => exact Nat.lt_trans ih (hbStep_lt h2)

theorem hb_irrefl [DecidableEq Edge] {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    (i : Fin acts.length) : ¬ HB G acts i i :=
  fun h => Nat.lt_irrefl i.1 (hb_lt h)

theorem hb_trans [DecidableEq Edge] {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {i j k : Fin acts.length} (h1 : HB G acts i j) (h2 : HB G acts j k) :
    HB G acts i k :=
  Relation.TransGen.trans h1 h2

/-! ## §1. Finite Network Executions & FIFO Send-Receive Matching -/

/-- A finite execution of `PointToPoint.network P`: a sequence of configurations and actions. -/
structure FinExec [DecidableEq Node] [DecidableEq Edge] {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) where
  acts : List (Action Node Edge M Input Output Local)
  states : Fin (acts.length + 1) → (c : Component Node Edge) → LocalState State M c
  init : (network P).initial (states 0)
  step : ∀ k : Fin acts.length,
    (network P).step (states ⟨k.1, Nat.lt_succ_of_lt k.2⟩) acts[k.1] (states ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

namespace FinExec

variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}
variable {P : Endpoints G State M Input Output Local}

/-- Extract node `u`'s state at index `k`. -/
def nodeAt (ex : FinExec P) (k : Fin (ex.acts.length + 1)) (u : Node) : State u :=
  ex.states k (.inl u)

/-- Extract edge `e`'s FIFO wire queue at index `k`. -/
def wireAt (ex : FinExec P) (k : Fin (ex.acts.length + 1)) (e : Edge) : List M :=
  ex.states k (.inr e)

lemma owner_eq_iff_role_ne_absent (P : Endpoints G State M Input Output Local)
    (u : Node) (a : Action Node Edge M Input Output Local) :
    (family P (.inl u)).role a ≠ .absent ↔ owner G a = u := by
  rw [family_role]
  cases a with
  | invoke i _ => simp [owner, role, PointToPoint.control, listener, eq_comm]
  | respond i _ => simp [owner, role, PointToPoint.control, listener, eq_comm]
  | stop i => simp [owner, role, PointToPoint.control, listener, eq_comm]
  | internal i _ => simp [owner, role, PointToPoint.control, listener, eq_comm]
  | send e _ => simp [owner, role, PointToPoint.control, listener, eq_comm]
  | receive e _ => simp [owner, role, PointToPoint.control, listener, eq_comm]

lemma node_step_at (ex : FinExec P) (k : Fin ex.acts.length) (u : Node) :
    if owner G ex.acts[k.1] = u then
      (P.process u).step (ex.nodeAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u) ex.acts[k.1]
        (ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u)
    else
      ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u = ex.nodeAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u := by
  have hComp := (ex.step k).2 (.inl u)
  have hPart := owner_eq_iff_role_ne_absent P u ex.acts[k.1]
  by_cases hOw : owner G ex.acts[k.1] = u
  · simp only [hOw, ↓reduceIte]
    have hR : (family P (.inl u)).role ex.acts[k.1] ≠ .absent := hPart.mpr hOw
    simp only [Participates, hR, ↓reduceIte] at hComp
    exact hComp
  · simp only [hOw, ↓reduceIte]
    have hR : (family P (.inl u)).role ex.acts[k.1] = .absent :=
      Classical.byContradiction fun h => hOw (hPart.mp h)
    simp only [Participates, hR, ↓reduceIte] at hComp
    exact hComp

lemma wire_step_at (ex : FinExec P) (k : Fin ex.acts.length) (e : Edge) :
    match ex.acts[k.1] with
    | .send e' m =>
      if e' = e then ex.wireAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e = ex.wireAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e ++ [m]
      else ex.wireAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e = ex.wireAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e
    | .receive e' m =>
      if e' = e then ex.wireAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e = m :: ex.wireAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e
      else ex.wireAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e = ex.wireAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e
    | _ => ex.wireAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e = ex.wireAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e := by
  have hComp := (ex.step k).2 (.inr e)
  cases hA : ex.acts[k.1] with
  | send e' m =>
    rw [hA] at hComp
    by_cases he : e' = e
    · subst he
      simp only [↓reduceIte, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
        reduceCtorEq] at hComp ⊢
      rcases hComp with ⟨⟨p, m'⟩, hEq, hSt⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      simpa [wireAt] using hSt
    · simp only [he, ↓reduceIte, Participates, family, fifo, LabeledFIFO.channel, port] at hComp ⊢
      exact hComp
  | receive e' m =>
    rw [hA] at hComp
    by_cases he : e' = e
    · subst he
      simp only [↓reduceIte, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
        reduceCtorEq] at hComp ⊢
      rcases hComp with ⟨⟨p, m'⟩, hEq, hSt⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      simpa [wireAt] using hSt
    · simp only [he, ↓reduceIte, Participates, family, fifo, LabeledFIFO.channel, port] at hComp ⊢
      exact hComp
  | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
    rw [hA] at hComp
    simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte] at hComp
    exact hComp

/-- FIFO queue balance invariant: at every index `k ≤ ex.acts.length`,
`edgeRecvs e (acts.take k) ++ wireAt k e = edgeSends e (acts.take k)`. -/
lemma fifo_balance (ex : FinExec P) (e : Edge) (k : Fin (ex.acts.length + 1)) :
    edgeRecvs e (ex.acts.take k.1) ++ ex.wireAt k e = edgeSends e (ex.acts.take k.1) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : ex.wireAt 0 e = [] := ex.init (.inr e)
    simpa [edgeRecvs, edgeSends] using h0
  | succ k ih =>
    have hkLt : k < ex.acts.length := Nat.lt_of_succ_lt_succ hk
    have ih' := ih (Nat.lt_succ_of_lt hkLt)
    have hTake : ex.acts.take (k + 1) = ex.acts.take k ++ [ex.acts[k]] := List.take_succ_eq_append_getElem hkLt
    have hW := ex.wire_step_at ⟨k, hkLt⟩ e
    rw [hTake]
    cases hA : ex.acts[k] with
    | send e' m =>
      rw [hA] at hW
      by_cases he : e' = e
      · subst he
        simp only [↓reduceIte] at hW
        have hR : edgeRecvs e' (ex.acts.take k ++ [Action.send e' m]) = edgeRecvs e' (ex.acts.take k) := by
          simp [edgeRecvs, List.filterMap_append]
        have hS : edgeSends e' (ex.acts.take k ++ [Action.send e' m]) = edgeSends e' (ex.acts.take k) ++ [m] := by
          simp [edgeSends, List.filterMap_append]
        rw [hR, hS, hW, ← List.append_assoc, ih']
      · simp only [he, ↓reduceIte] at hW
        have hR : edgeRecvs e (ex.acts.take k ++ [Action.send e' m]) = edgeRecvs e (ex.acts.take k) := by
          simp [edgeRecvs, List.filterMap_append]
        have hS : edgeSends e (ex.acts.take k ++ [Action.send e' m]) = edgeSends e (ex.acts.take k) := by
          simp [edgeSends, List.filterMap_append, he]
        rw [hR, hS, hW, ih']
    | receive e' m =>
      rw [hA] at hW
      by_cases he : e' = e
      · subst he
        simp only [↓reduceIte] at hW
        have hR : edgeRecvs e' (ex.acts.take k ++ [Action.receive e' m]) = edgeRecvs e' (ex.acts.take k) ++ [m] := by
          simp [edgeRecvs, List.filterMap_append]
        have hS : edgeSends e' (ex.acts.take k ++ [Action.receive e' m]) = edgeSends e' (ex.acts.take k) := by
          simp [edgeSends, List.filterMap_append]
        rw [hR, hS, List.append_assoc, List.singleton_append, ← hW, ih']
      · simp only [he, ↓reduceIte] at hW
        have hR : edgeRecvs e (ex.acts.take k ++ [Action.receive e' m]) = edgeRecvs e (ex.acts.take k) := by
          simp [edgeRecvs, List.filterMap_append, he]
        have hS : edgeSends e (ex.acts.take k ++ [Action.receive e' m]) = edgeSends e (ex.acts.take k) := by
          simp [edgeSends, List.filterMap_append]
        rw [hR, hS, hW, ih']
    | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
      rw [hA] at hW
      have hR : edgeRecvs e (ex.acts.take k ++ [ex.acts[k]]) = edgeRecvs e (ex.acts.take k) := by
        rw [hA]; simp [edgeRecvs, List.filterMap_append]
      have hS : edgeSends e (ex.acts.take k ++ [ex.acts[k]]) = edgeSends e (ex.acts.take k) := by
        rw [hA]; simp [edgeSends, List.filterMap_append]
      rw [← hA, hR, hS, hW, ih']

omit [DecidableEq Node] in
lemma edgeSends_length_eq_sendRank (e : Edge) (acts : List (Action Node Edge M Input Output Local)) (k : Nat) :
    (edgeSends e (acts.take k)).length = sendRank e acts k := by
  unfold edgeSends sendRank
  induction (acts.take k) with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | send e' m => by_cases he : e' = e <;> simp [he, ih]
    | _ => simp [ih]

omit [DecidableEq Node] in
lemma edgeRecvs_length_eq_recvRank (e : Edge) (acts : List (Action Node Edge M Input Output Local)) (k : Nat) :
    (edgeRecvs e (acts.take k)).length = recvRank e acts k := by
  unfold edgeRecvs recvRank
  induction (acts.take k) with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | receive e' m => by_cases he : e' = e <;> simp [he, ih]
    | _ => simp [ih]

omit [DecidableEq Node] in
lemma exists_send_of_rank (e : Edge) (acts : List (Action Node Edge M Input Output Local)) :
    ∀ k ≤ acts.length, ∀ r (hr : r < (edgeSends e (acts.take k)).length),
      ∃ i : Fin acts.length, i.1 < k ∧
        acts[i.1] = .send e ((edgeSends e (acts.take k))[r]'hr) ∧
        sendRank e acts i.1 = r := by
  intro k hk
  induction k with
  | zero => intro r hr; simp [edgeSends] at hr
  | succ k ih =>
    intro r hr
    have hkLt : k < acts.length := Nat.lt_of_succ_le hk
    have hTake : acts.take (k + 1) = acts.take k ++ [acts[k]] := List.take_succ_eq_append_getElem hkLt
    cases hA : acts[k] with
    | send e' m =>
      by_cases he : e' = e
      · subst he
        have hES : edgeSends e' (acts.take (k + 1)) = edgeSends e' (acts.take k) ++ [m] := by
          rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
        by_cases hrl : r < (edgeSends e' (acts.take k)).length
        · obtain ⟨i, hiLt, hiA, hiR⟩ := ih (Nat.le_of_succ_le hk) r hrl
          refine ⟨i, Nat.lt_succ_of_lt hiLt, ?_, hiR⟩
          have hEq : (edgeSends e' (acts.take (k + 1)))[r]'hr = (edgeSends e' (acts.take k))[r]'hrl := by
            simp only [hES, List.getElem_append_left hrl]
          rw [hEq]; exact hiA
        · have hrEq : r = (edgeSends e' (acts.take k)).length := by
            rw [hES, List.length_append, List.length_singleton] at hr; omega
          refine ⟨⟨k, hkLt⟩, Nat.lt_succ_self k, ?_, ?_⟩
          · have hEq : (edgeSends e' (acts.take (k + 1)))[r]'hr = m := by
              simp only [hES]
              rw [List.getElem_append_right (Nat.le_of_not_lt hrl)]
              simp [hrEq]
            rw [hEq]; exact hA
          · rw [hrEq, edgeSends_length_eq_sendRank]
      · have hES : edgeSends e (acts.take (k + 1)) = edgeSends e (acts.take k) := by
          rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends, he]
        have hrl : r < (edgeSends e (acts.take k)).length := by rwa [hES] at hr
        obtain ⟨i, hiLt, hiA, hiR⟩ := ih (Nat.le_of_succ_le hk) r hrl
        refine ⟨i, Nat.lt_succ_of_lt hiLt, ?_, hiR⟩
        have hEq : (edgeSends e (acts.take (k + 1)))[r]'hr = (edgeSends e (acts.take k))[r]'hrl := by
          simp [hES]
        rw [hEq]; exact hiA
    | _ =>
      have hES : edgeSends e (acts.take (k + 1)) = edgeSends e (acts.take k) := by
        rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
      have hrl : r < (edgeSends e (acts.take k)).length := by rwa [hES] at hr
      obtain ⟨i, hiLt, hiA, hiR⟩ := ih (Nat.le_of_succ_le hk) r hrl
      refine ⟨i, Nat.lt_succ_of_lt hiLt, ?_, hiR⟩
      have hEq : (edgeSends e (acts.take (k + 1)))[r]'hr = (edgeSends e (acts.take k))[r]'hrl := by
        simp [hES]
      rw [hEq]; exact hiA

/-- Every `.receive e m` at index `j` in `FinExec P` has a matching `.send e m` at some `i < j`
with `sendRank e acts i = recvRank e acts j` (hence `HBStep G acts i j`). -/
theorem fifo_matching_send (ex : FinExec P) {j : Fin ex.acts.length} {e : Edge} {m : M}
    (hRecv : ex.acts[j.1] = .receive e m) :
    ∃ i : Fin ex.acts.length, i.1 < j.1 ∧
      ex.acts[i.1] = .send e m ∧
      sendRank e ex.acts i.1 = recvRank e ex.acts j.1 ∧
      HBStep G ex.acts i j := by
  have hBal := ex.fifo_balance e ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have hTake : ex.acts.take (j.1 + 1) = ex.acts.take j.1 ++ [ex.acts[j.1]] :=
    List.take_succ_eq_append_getElem j.2
  have hRec : edgeRecvs e (ex.acts.take (j.1 + 1)) = edgeRecvs e (ex.acts.take j.1) ++ [m] := by
    rw [hTake, edgeRecvs, List.filterMap_append, hRecv]; simp [edgeRecvs]
  have hSnd : edgeSends e (ex.acts.take (j.1 + 1)) = edgeSends e (ex.acts.take j.1) := by
    rw [hTake, edgeSends, List.filterMap_append, hRecv]; simp [edgeSends]
  rw [hRec, hSnd] at hBal
  let r := recvRank e ex.acts j.1
  have hrEq : r = (edgeRecvs e (ex.acts.take j.1)).length := (edgeRecvs_length_eq_recvRank e ex.acts j.1).symm
  have hrLt : r < (edgeSends e (ex.acts.take j.1)).length := by
    rw [← hBal, List.length_append, List.length_append, List.length_singleton]; omega
  obtain ⟨i, hiLt, hiA, hiR⟩ := exists_send_of_rank e ex.acts j.1 (Nat.le_of_lt j.2) r hrLt
  have hMsgEq : (edgeSends e (ex.acts.take j.1))[r]'hrLt = m := by
    have hElem : (edgeRecvs e (ex.acts.take j.1) ++ [m] ++ ex.wireAt ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ e)[r]'(by rw [hBal]; exact hrLt) = m := by
      have h1 : r < (edgeRecvs e (ex.acts.take j.1) ++ [m]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_eq hrEq.symm)]
      simp [hrEq]
    simpa [hBal] using hElem
  rw [hMsgEq] at hiA
  exact ⟨i, hiLt, hiA, hiR, Or.inr ⟨hiLt, e, m, m, hiA, hRecv, hiR⟩⟩

end FinExec

/-! ## §2. Causal Reordering Theorem (Lynch Theorem 18.1) -/

/-- A permutation `σ : Equiv.Perm (Fin acts.length)` respects happened-before `HB G acts`. -/
def RespectsHB [DecidableEq Edge] (G : Topology Node Edge)
    (acts : List (Action Node Edge M Input Output Local))
    (σ : Equiv.Perm (Fin acts.length)) : Prop :=
  ∀ i j : Fin acts.length, HB G acts i j → (σ i).1 < (σ j).1

/-- Action list reordered by `σ`: position `k` gets original action `acts[σ.symm k]`. -/
def reorderActs (acts : List (Action Node Edge M Input Output Local))
    (σ : Equiv.Perm (Fin acts.length)) :
    List (Action Node Edge M Input Output Local) :=
  List.ofFn fun k : Fin acts.length => acts[(σ.symm k).1]

lemma reorderActs_length (acts : List (Action Node Edge M Input Output Local))
    (σ : Equiv.Perm (Fin acts.length)) :
    (reorderActs acts σ).length = acts.length := by
  simp [reorderActs]

lemma reorderActs_getElem (acts : List (Action Node Edge M Input Output Local))
    (σ : Equiv.Perm (Fin acts.length)) (k : Nat) (hk : k < acts.length) :
    (reorderActs acts σ)[k]'(by rw [reorderActs_length]; exact hk) = acts[(σ.symm ⟨k, hk⟩).1] := by
  simp [reorderActs]

private lemma filter_take_length_eq_card {α : Type} (l : List α) (p : α → Bool) (k : Nat) (hk : k ≤ l.length) :
    ((l.take k).filter p).length =
      (Finset.univ.filter fun i : Fin l.length => i.1 < k ∧ p l[i.1] = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkLt : k < l.length := Nat.lt_of_succ_le hk
    have hTake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hkLt
    rw [hTake, List.filter_append, List.length_append, ih (Nat.le_of_succ_le hk)]
    by_cases hp : p l[k] = true
    · have hEq : (Finset.univ.filter fun i : Fin l.length => i.1 < k + 1 ∧ p l[i.1] = true) =
          insert ⟨k, hkLt⟩ (Finset.univ.filter fun i : Fin l.length => i.1 < k ∧ p l[i.1] = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hlt, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact Or.inr ⟨h1, hpi⟩
          · exact Or.inl h2
        · rintro (hEq | ⟨h1, hpi⟩)
          · exact ⟨by omega, by simpa [hEq] using hp⟩
          · exact ⟨Nat.lt_succ_of_lt h1, hpi⟩
      have hNotMem : (⟨k, hkLt⟩ : Fin l.length) ∉
          (Finset.univ.filter fun i : Fin l.length => i.1 < k ∧ p l[i.1] = true) := by
        simp
      rw [hEq, Finset.card_insert_of_notMem hNotMem]
      simp [hp]
    · have hpf : p l[k] = false := Bool.eq_false_iff.mpr hp
      have hEq : (Finset.univ.filter fun i : Fin l.length => i.1 < k + 1 ∧ p l[i.1] = true) =
          (Finset.univ.filter fun i : Fin l.length => i.1 < k ∧ p l[i.1] = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact ⟨h1, hpi⟩
          · exfalso; exact hp (h2 ▸ hpi)
        · rintro ⟨h1, hpi⟩; exact ⟨Nat.lt_succ_of_lt h1, hpi⟩
      rw [hEq]; simp [hpf]

private lemma list_eq_of_perm_le {α : Type} [PartialOrder α] {l₁ l₂ : List α}
    (hPerm : l₁.Perm l₂) (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ :=
  hPerm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h1 h2

private lemma filter_ofFn_eq_of_order_preserving {α : Type} {n : Nat}
    (f : Fin n → α) (p : α → Bool) (σ : Equiv.Perm (Fin n))
    (hMono : ∀ i j : Fin n, p (f i) = true → p (f j) = true → i.1 < j.1 → (σ i).1 < (σ j).1) :
    ((List.ofFn (fun k => f (σ.symm k))).filter p) = ((List.ofFn f).filter p) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => p (f i) = true)
  let T : Finset (Fin n) := Finset.univ.filter (fun k => p (f (σ.symm k)) = true)
  have hFilterEq : ∀ (g : Fin n → α),
      (List.ofFn g).filter p =
        ((Finset.univ.filter (fun i : Fin n => p (g i) = true)).sort (· ≤ ·)).map g := by
    intro g
    rw [List.ofFn_eq_map, List.filter_map]
    congr 1
    have hSort : (Finset.univ.filter (fun i : Fin n => p (g i) = true)).sort (· ≤ ·) =
        (List.finRange n).filter (fun i => p (g i)) := by
      have hNodup : ((List.finRange n).filter (fun i => p (g i))).Nodup :=
        (List.nodup_finRange n).filter _
      have hSorted : ((List.finRange n).filter (fun i => p (g i))).Pairwise (· ≤ ·) :=
        ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)).filter _
      apply list_eq_of_perm_le _ (Finset.pairwise_sort _ _) hSorted
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hNodup]
      intro x
      simp [Finset.mem_sort, List.mem_filter, List.mem_finRange]
    exact hSort.symm
  rw [hFilterEq (fun k => f (σ.symm k)), hFilterEq f]
  have hMapT : (T.sort (· ≤ ·)).map σ.symm = S.sort (· ≤ ·) := by
    apply list_eq_of_perm_le
    · rw [List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map σ.symm.injective) (Finset.sort_nodup _ _)]
      intro x
      simp only [List.mem_map, Finset.mem_sort, S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx; exact ⟨σ x, by simpa using hx, by simp⟩
    · rw [List.pairwise_map]
      refine (Finset.pairwise_sort T (· ≤ ·)).imp_of_mem ?_
      intro a b ha hb hab
      rw [Finset.mem_sort] at ha hb
      have haP : p (f (σ.symm a)) = true := (Finset.mem_filter.mp ha).2
      have hbP : p (f (σ.symm b)) = true := (Finset.mem_filter.mp hb).2
      by_contra hNotLe
      have hLt : (σ.symm b).1 < (σ.symm a).1 := Nat.lt_of_not_ge hNotLe
      have hSig := hMono (σ.symm b) (σ.symm a) hbP haP hLt
      simp only [Equiv.apply_symm_apply] at hSig
      exact absurd hab (not_le.mpr hSig)
    · exact Finset.pairwise_sort S (· ≤ ·)
  rw [← hMapT, List.map_map]
  rfl

/-- For any permutation `σ` respecting `HB`, every node `u` sees the EXACT same local action sequence! -/
theorem causal_reordering_preserves_nodeActs [DecidableEq Node] [DecidableEq Edge]
    {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {σ : Equiv.Perm (Fin acts.length)} (hResp : RespectsHB G acts σ) (u : Node) :
    nodeActs G u (reorderActs acts σ) = nodeActs G u acts := by
  unfold nodeActs reorderActs
  have hActs : acts = List.ofFn (fun i : Fin acts.length => acts[i.1]) := by
    apply List.ext_getElem <;> simp
  conv_rhs => rw [hActs]
  apply filter_ofFn_eq_of_order_preserving (fun i : Fin acts.length => acts[i.1])
    (fun a => decide (owner G a = u)) σ
  intro i j hi hj hlt
  have hi' : owner G acts[i.1] = u := of_decide_eq_true hi
  have hj' : owner G acts[j.1] = u := of_decide_eq_true hj
  exact hResp i j (Relation.TransGen.single (Or.inl ⟨hlt, hi'.trans hj'.symm⟩))

/-- For any permutation `σ` respecting `HB`, every edge `e` sees the EXACT same sequence of sends! -/
theorem causal_reordering_preserves_edgeSends [DecidableEq Edge]
    {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {σ : Equiv.Perm (Fin acts.length)} (hResp : RespectsHB G acts σ) (e : Edge) :
    edgeSends e (reorderActs acts σ) = edgeSends e acts := by
  have hFilter : (reorderActs acts σ).filter (fun a => match a with | .send e' _ => decide (e' = e) | _ => false) =
      acts.filter (fun a => match a with | .send e' _ => decide (e' = e) | _ => false) := by
    unfold reorderActs
    have hActs : acts = List.ofFn (fun i : Fin acts.length => acts[i.1]) := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [hActs]
    apply filter_ofFn_eq_of_order_preserving (fun i : Fin acts.length => acts[i.1])
      (fun a => match a with | .send e' _ => decide (e' = e) | _ => false) σ
    intro i j hi hj hlt
    have hiS : owner G acts[i.1] = G.source e := by
      cases hAi : acts[i.1] <;> simp [hAi] at hi
      subst hi; rfl
    have hjS : owner G acts[j.1] = G.source e := by
      cases hAj : acts[j.1] <;> simp [hAj] at hj
      subst hj; rfl
    exact hResp i j (Relation.TransGen.single (Or.inl ⟨hlt, hiS.trans hjS.symm⟩))
  have hMap : ∀ l : List (Action Node Edge M Input Output Local),
      edgeSends e l = (l.filter (fun a => match a with | .send e' _ => decide (e' = e) | _ => false)).filterMap
        (fun a => match a with | .send e' m => if e' = e then some m else none | _ => none) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold edgeSends at ih ⊢
      cases a with
      | send e' m =>
        by_cases he : e' = e
        · subst he; simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, decide_true]; congr 1
        · simp only [List.filterMap_cons, List.filter_cons, he, ↓reduceIte, decide_false]; exact ih
      | _ => simp only [List.filterMap_cons, List.filter_cons]; exact ih
  rw [hMap (reorderActs acts σ), hMap acts, hFilter]

/-- For any permutation `σ` respecting `HB`, every edge `e` sees the EXACT same sequence of receives! -/
theorem causal_reordering_preserves_edgeRecvs [DecidableEq Edge]
    {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {σ : Equiv.Perm (Fin acts.length)} (hResp : RespectsHB G acts σ) (e : Edge) :
    edgeRecvs e (reorderActs acts σ) = edgeRecvs e acts := by
  have hFilter : (reorderActs acts σ).filter (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false) =
      acts.filter (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false) := by
    unfold reorderActs
    have hActs : acts = List.ofFn (fun i : Fin acts.length => acts[i.1]) := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [hActs]
    apply filter_ofFn_eq_of_order_preserving (fun i : Fin acts.length => acts[i.1])
      (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false) σ
    intro i j hi hj hlt
    have hiT : owner G acts[i.1] = G.target e := by
      cases hAi : acts[i.1] <;> simp [hAi] at hi
      subst hi; rfl
    have hjT : owner G acts[j.1] = G.target e := by
      cases hAj : acts[j.1] <;> simp [hAj] at hj
      subst hj; rfl
    exact hResp i j (Relation.TransGen.single (Or.inl ⟨hlt, hiT.trans hjT.symm⟩))
  have hMap : ∀ l : List (Action Node Edge M Input Output Local),
      edgeRecvs e l = (l.filter (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false)).filterMap
        (fun a => match a with | .receive e' m => if e' = e then some m else none | _ => none) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold edgeRecvs at ih ⊢
      cases a with
      | receive e' m =>
        by_cases he : e' = e
        · subst he; simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, decide_true]; congr 1
        · simp only [List.filterMap_cons, List.filter_cons, he, ↓reduceIte, decide_false]; exact ih
      | _ => simp only [List.filterMap_cons, List.filter_cons]; exact ih
  rw [hMap (reorderActs acts σ), hMap acts, hFilter]

/-- **Causal Reordering Theorem (Lynch Theorem 18.1)**:
For ANY finite execution `ex : FinExec P` of `PointToPoint.network P` and ANY permutation
`σ : Equiv.Perm (Fin ex.acts.length)` respecting `HB G ex.acts`, there exists a valid finite
execution `ex' : FinExec P` with:
1. `ex'.acts = reorderActs ex.acts σ` (the reordered event sequence),
2. `ex'.states 0 = ex.states 0` (same initial configuration),
3. `ex'.states ⟨ex'.acts.length, _⟩ = ex.states ⟨ex.acts.length, _⟩` (same final configuration),
4. Every node `u` has the exact same local action sequence `nodeActs G u ex'.acts = nodeActs G u ex.acts`. -/
theorem causal_reordering_valid_execution [DecidableEq Node] [DecidableEq Edge]
    {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (σ : Equiv.Perm (Fin ex.acts.length))
    (hResp : RespectsHB G ex.acts σ) :
    ∃ ex' : FinExec P,
      ex'.acts = reorderActs ex.acts σ ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) := by
  classical
  let acts' := reorderActs ex.acts σ
  have hLen : acts'.length = ex.acts.length := reorderActs_length ex.acts σ
  let nodeCount : Node → Nat → Nat := fun u k =>
    ((acts'.take k).filter (fun a => decide (owner G a = u))).length
  let origNodeIdxs : Node → List (Fin ex.acts.length) := fun u =>
    (List.finRange ex.acts.length).filter (fun i => decide (owner G ex.acts[i.1] = u))
  let origNodeState : (u : Node) → Nat → State u := fun u r =>
    match r with
    | 0 => ex.nodeAt 0 u
    | r' + 1 =>
      if h : r' < (origNodeIdxs u).length then
        ex.nodeAt ⟨((origNodeIdxs u)[r']'h).1 + 1, Nat.succ_lt_succ ((origNodeIdxs u)[r']'h).2⟩ u
      else
        ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u
  have hIdleStay : ∀ (u : Node) (a b : Nat) (ha : a ≤ b) (hb : b ≤ ex.acts.length),
      (∀ m, a ≤ m → (hm : m < b) → owner G (ex.acts[m]'(Nat.lt_of_lt_of_le hm hb)) ≠ u) →
      ex.nodeAt ⟨b, Nat.lt_succ_of_le hb⟩ u = ex.nodeAt ⟨a, Nat.lt_succ_of_le (le_trans ha hb)⟩ u := by
    intro u a b ha hb hNo
    induction b, ha using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hmLt : m < ex.acts.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hb
      have hStep := ex.node_step_at ⟨m, hmLt⟩ u
      have hNe : owner G ex.acts[m] ≠ u := hNo m hm (Nat.lt_succ_self m)
      simp only [hNe, ↓reduceIte] at hStep
      rw [hStep]
      exact ih (Nat.le_of_succ_le hb) (fun t ht1 ht2 => hNo t ht1 (Nat.lt_succ_of_lt ht2))
  have hOrigStep : ∀ (u : Node) (r : Nat) (hr : r < (origNodeIdxs u).length),
      (P.process u).step (origNodeState u r) ex.acts[((origNodeIdxs u)[r]'hr).1] (origNodeState u (r + 1)) := by
    intro u r hr
    let idx := (origNodeIdxs u)[r]'hr
    have hIdxMem : idx ∈ origNodeIdxs u := List.getElem_mem hr
    have hIdxOw : owner G ex.acts[idx.1] = u := of_decide_eq_true (List.mem_filter.mp hIdxMem).2
    have hStep := ex.node_step_at idx u
    simp only [hIdxOw, ↓reduceIte] at hStep
    have hRhs : origNodeState u (r + 1) = ex.nodeAt ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩ u := by
      simp [origNodeState, hr, idx]
    rw [hRhs]
    suffices hLhs : origNodeState u r = ex.nodeAt ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ u by
      rw [hLhs]; exact hStep
    cases r with
    | zero =>
      symm
      apply hIdleStay u 0 idx.1 (Nat.zero_le _) (Nat.le_of_lt idx.2)
      intro m _ hm hOw
      have hmMem : (⟨m, Nat.lt_trans hm idx.2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      rcases Nat.eq_zero_or_pos p with rfl | hpPos
      · have hEq : idx.1 = m := by simpa [idx] using congrArg Fin.val hpEq
        omega
      · have hLt : ((origNodeIdxs u)[0]'hr).1 < ((origNodeIdxs u)[p]'hpLt).1 :=
          List.pairwise_iff_getElem.mp hSorted 0 p hr hpLt hpPos
        rw [hpEq] at hLt; change idx.1 < m at hLt; omega
    | succ r' =>
      have hr'Lt : r' < (origNodeIdxs u).length := Nat.lt_of_succ_lt hr
      let prev := (origNodeIdxs u)[r']'hr'Lt
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hPrevLt : prev.1 < idx.1 :=
        List.pairwise_iff_getElem.mp hSorted r' (r' + 1) hr'Lt hr (Nat.lt_succ_self r')
      have hLhsDef : origNodeState u (r' + 1) = ex.nodeAt ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩ u := by
        simp [origNodeState, hr'Lt, prev]
      rw [hLhsDef]; symm
      apply hIdleStay u (prev.1 + 1) idx.1 (Nat.succ_le_of_lt hPrevLt) (Nat.le_of_lt idx.2)
      intro m hm1 hm2 hOw
      have hmMem : (⟨m, Nat.lt_trans hm2 idx.2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      rcases lt_trichotomy p r' with hp1 | rfl | hp2
      · have hLt := List.pairwise_iff_getElem.mp hSorted p r' hpLt hr'Lt hp1
        rw [hpEq] at hLt; change m < prev.1 at hLt; omega
      · have hEq : m = prev.1 := congrArg Fin.val hpEq.symm
        omega
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hp2) with hp3 | rfl
        · have hLt := List.pairwise_iff_getElem.mp hSorted (r' + 1) p hr hpLt hp3
          rw [hpEq] at hLt; change idx.1 < m at hLt; omega
        · have hEq : m = idx.1 := congrArg Fin.val hpEq.symm
          omega
  have hOrigFinal : ∀ u : Node,
      origNodeState u (origNodeIdxs u).length = ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u := by
    intro u
    cases hL : (origNodeIdxs u).length with
    | zero =>
      symm
      apply hIdleStay u 0 ex.acts.length (Nat.zero_le _) le_rfl
      intro m _ hm hOw
      have hmMem : (⟨m, hm⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      have hPos : 0 < (origNodeIdxs u).length := List.length_pos_of_mem hmMem
      omega
    | succ r' =>
      have hr'Lt : r' < (origNodeIdxs u).length := by omega
      let prev := (origNodeIdxs u)[r']'hr'Lt
      have hDef : origNodeState u (r' + 1) = ex.nodeAt ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩ u := by
        simp [origNodeState, hr'Lt, prev]
      rw [hDef]; symm
      apply hIdleStay u (prev.1 + 1) ex.acts.length (Nat.succ_le_of_lt prev.2) le_rfl
      intro m hm1 hm2 hOw
      have hmMem : (⟨m, hm2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : p < r' + 1)) with hp1 | rfl
      · have hLt := List.pairwise_iff_getElem.mp hSorted p r' hpLt hr'Lt hp1
        rw [hpEq] at hLt; change m < prev.1 at hLt; omega
      · have hEq : m = prev.1 := congrArg Fin.val hpEq.symm
        omega
  have hNodeMatch : ∀ (k : Fin acts'.length) (u : Node),
      owner G acts'[k.1] = u →
      ∃ hlt : nodeCount u k.1 < (origNodeIdxs u).length,
        (origNodeIdxs u)[nodeCount u k.1]'hlt = σ.symm ⟨k.1, hLen ▸ k.2⟩ := by
    intro k u hOw
    let origI : Fin ex.acts.length := σ.symm ⟨k.1, hLen ▸ k.2⟩
    have hActK : acts'[k.1] = ex.acts[origI.1] := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
    have hOwOrig : owner G ex.acts[origI.1] = u := by rwa [← hActK]
    have hMem : origI ∈ origNodeIdxs u := by
      simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOwOrig]
    obtain ⟨r, hrLt, hrEq⟩ := List.mem_iff_getElem.mp hMem
    have hCountEq : nodeCount u k.1 = r := by
      have hC1 : nodeCount u k.1 =
          (Finset.univ.filter fun j : Fin acts'.length => j.1 < k.1 ∧ decide (owner G acts'[j.1] = u) = true).card :=
        filter_take_length_eq_card acts' (fun a => decide (owner G a = u)) k.1 (Nat.le_of_lt k.2)
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hRCard : r = (Finset.univ.filter fun i : Fin ex.acts.length => i.1 < origI.1 ∧ decide (owner G ex.acts[i.1] = u) = true).card := by
        have hF : (List.finRange ex.acts.length).filter (fun i => decide (i.1 < origI.1)) =
            (List.finRange ex.acts.length).take origI.1 := by
          apply list_eq_of_perm_le _ (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).filter _)
            (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).take)
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).take)]
          intro x; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro hx; rw [List.mem_iff_getElem]; refine ⟨x.1, by simp [Nat.le_of_lt origI.2, hx], by simp⟩
          · intro hx; obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hx
            simp only [List.getElem_take, List.getElem_finRange] at hpe
            simp only [List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt origI.2)] at hp
            rw [← hpe]; exact hp
        have hTakeFin : ex.acts.take origI.1 =
            ((List.finRange ex.acts.length).filter (fun i => decide (i.1 < origI.1))).map (fun i => ex.acts[i.1]) := by
          rw [hF]
          apply List.ext_getElem
          · simp [Nat.le_of_lt origI.2]
          · intro p hp1 hp2; simp
        have hEqTake : ((ex.acts.take origI.1).filter (fun a => decide (owner G a = u))).length = r := by
          have hFilt : (ex.acts.take origI.1).filter (fun a => decide (owner G a = u)) =
              ((origNodeIdxs u).take r).map (fun i => ex.acts[i.1]) := by
            rw [hTakeFin, List.filter_map, List.filter_filter]
            congr 1
            have hComm : (List.finRange ex.acts.length).filter (fun x => decide (owner G ex.acts[x.1] = u) && decide (x.1 < origI.1)) =
                (origNodeIdxs u).take r := by
              apply list_eq_of_perm_le _ (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).filter _)
                ((hSorted.imp (fun h => le_of_lt h)).take)
              rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (((List.nodup_finRange _).filter _).take)]
              intro x
              simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨hxOw, hxLt⟩
                have hxMem : x ∈ origNodeIdxs u := by simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hxOw]
                obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hxMem
                have hpLtR : p < r := by
                  by_contra hGe
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
                  · rw [hrEq] at hpEq; rw [← hpEq] at hxLt; exact Nat.lt_irrefl _ hxLt
                  · have hGt2 := List.pairwise_iff_getElem.mp hSorted r p hrLt hpLt hGt
                    rw [hrEq, hpEq] at hGt2; exact Nat.lt_asymm hxLt hGt2
                rw [List.mem_iff_getElem]
                refine ⟨p, ?_, ?_⟩
                · rw [List.length_take]; change p < min r (origNodeIdxs u).length; omega
                · rw [List.getElem_take]; exact hpEq
              · intro hx
                obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hx
                rw [List.length_take] at hpLt
                change p < min r (origNodeIdxs u).length at hpLt
                have hpLtR : p < r := (lt_min_iff.mp hpLt).1
                simp only [List.getElem_take] at hpEq
                have hPmem : (origNodeIdxs u)[p]'(Nat.lt_trans hpLtR hrLt) ∈ origNodeIdxs u :=
                  List.getElem_mem (Nat.lt_trans hpLtR hrLt)
                have hPlt : ((origNodeIdxs u)[p]'(Nat.lt_trans hpLtR hrLt)).1 < origI.1 := by
                  rw [← hrEq]; exact List.pairwise_iff_getElem.mp hSorted p r (Nat.lt_trans hpLtR hrLt) hrLt hpLtR
                rw [← hpEq]
                exact ⟨of_decide_eq_true (List.mem_filter.mp hPmem).2, hPlt⟩
            exact hComm
          rw [hFilt, List.length_map, List.length_take, min_eq_left (Nat.le_of_lt hrLt)]
        exact hEqTake.symm.trans (filter_take_length_eq_card ex.acts (fun a => decide (owner G a = u)) origI.1 (Nat.le_of_lt origI.2))
      have hBijCard : (Finset.univ.filter fun j : Fin acts'.length => j.1 < k.1 ∧ decide (owner G acts'[j.1] = u) = true).card =
          (Finset.univ.filter fun i : Fin ex.acts.length => i.1 < origI.1 ∧ decide (owner G ex.acts[i.1] = u) = true).card := by
        refine Finset.card_bij (fun j _ => σ.symm ⟨j.1, hLen ▸ j.2⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
          have hAj : acts'[j.1] = ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
          have hOwJ : owner G ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] = u := by rw [← hAj]; exact hj.2
          refine ⟨?_, hOwJ⟩
          by_contra hNotLt
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hNotLt) with hEq | hGt
          · have hFinEq : origI = σ.symm ⟨j.1, hLen ▸ j.2⟩ := Fin.ext hEq
            have hApp := congrArg σ hFinEq
            simp only [origI, Equiv.apply_symm_apply] at hApp
            have hKJ : k.1 = j.1 := by simpa using congrArg Fin.val hApp
            omega
          · have hSig := hResp origI (σ.symm ⟨j.1, hLen ▸ j.2⟩)
              (Relation.TransGen.single (Or.inl ⟨hGt, hOwOrig.trans hOwJ.symm⟩))
            simp only [origI, Equiv.apply_symm_apply] at hSig
            exact Nat.lt_asymm hj.1 hSig
        · intro j1 _ j2 _ hEq
          have hApp := congrArg σ hEq
          simp only [Equiv.apply_symm_apply] at hApp
          exact Fin.ext (by simpa using congrArg Fin.val hApp)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
          let j : Fin acts'.length := ⟨(σ i).1, hLen.symm ▸ (σ i).2⟩
          refine ⟨j, ?_, by simp [j]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hSig := hResp i origI (Relation.TransGen.single (Or.inl ⟨hi.1, hi.2.trans hOwOrig.symm⟩))
          simp only [origI, Equiv.apply_symm_apply] at hSig
          refine ⟨hSig, ?_⟩
          have hAj : acts'[j.1] = ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
          have hSym : σ.symm ⟨j.1, hLen ▸ j.2⟩ = i := by simp [j]
          rw [hAj]; simp only [hSym]; exact hi.2
      exact hC1.trans (hBijCard.trans hRCard.symm)
    exact ⟨hCountEq ▸ hrLt, by simp only [hCountEq]; exact hrEq⟩
  have hPrefixEdge : ∀ (e : Edge) (k : Nat) (hk : k ≤ acts'.length),
      ∃ q : List M, edgeRecvs e (acts'.take k) ++ q = edgeSends e (acts'.take k) := by
    intro e k hk
    have hLenLe : (edgeRecvs e (acts'.take k)).length ≤ (edgeSends e (acts'.take k)).length := by
      rw [FinExec.edgeRecvs_length_eq_recvRank, FinExec.edgeSends_length_eq_sendRank]
      unfold recvRank sendRank
      rw [filter_take_length_eq_card acts' _ k hk, filter_take_length_eq_card acts' _ k hk]
      let recSet := Finset.univ.filter fun j : Fin acts'.length =>
        j.1 < k ∧ (match acts'[j.1] with | .receive e' _ => decide (e' = e) | _ => false) = true
      let sndSet := Finset.univ.filter fun j : Fin acts'.length =>
        j.1 < k ∧ (match acts'[j.1] with | .send e' _ => decide (e' = e) | _ => false) = true
      have hMap : ∀ j ∈ recSet, ∃ jS ∈ sndSet,
          sendRank e ex.acts (σ.symm ⟨jS.1, hLen ▸ jS.2⟩).1 = recvRank e ex.acts (σ.symm ⟨j.1, hLen ▸ j.2⟩).1 := by
        intro j hj
        simp only [recSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let origJ : Fin ex.acts.length := σ.symm ⟨j.1, hLen ▸ j.2⟩
        have hAj : acts'[j.1] = ex.acts[origJ.1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
        cases hRec : ex.acts[origJ.1] with
        | receive e' m =>
          rw [hAj, hRec] at hj
          have he : e' = e := of_decide_eq_true hj.2
          subst he
          obtain ⟨origI, _, hSendI, hRankEq, hHB⟩ := ex.fifo_matching_send hRec
          have hSig := hResp origI origJ (Relation.TransGen.single hHB)
          simp only [origJ, Equiv.apply_symm_apply] at hSig
          let jS : Fin acts'.length := ⟨(σ origI).1, hLen.symm ▸ (σ origI).2⟩
          refine ⟨jS, ?_, ?_⟩
          · simp only [sndSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Nat.lt_trans hSig hj.1, ?_⟩
            have hAjS : acts'[jS.1] = ex.acts[(σ.symm ⟨jS.1, hLen ▸ jS.2⟩).1] := reorderActs_getElem ex.acts σ jS.1 (hLen ▸ jS.2)
            have hSym : σ.symm ⟨jS.1, hLen ▸ jS.2⟩ = origI := by simp [jS]
            rw [hAjS]; simp only [hSym]; rw [hSendI]; simp
          · have hSym : σ.symm ⟨jS.1, hLen ▸ jS.2⟩ = origI := by simp [jS]
            rw [hSym]; exact hRankEq
        | _ => rw [hAj, hRec] at hj; simp at hj
      have hRecvRankInj : ∀ (a b : Fin ex.acts.length) (ma mb : M),
          ex.acts[a.1] = .receive e ma → ex.acts[b.1] = .receive e mb →
          recvRank e ex.acts a.1 = recvRank e ex.acts b.1 → a = b := by
        intro a b ma mb ha hb hEq
        by_contra hNe
        have hStrict : ∀ (x y : Fin ex.acts.length) (mx : M), x.1 < y.1 →
            ex.acts[x.1] = .receive e mx → recvRank e ex.acts x.1 < recvRank e ex.acts y.1 := by
          intro x y mx hxy hx
          unfold recvRank
          rw [filter_take_length_eq_card ex.acts _ x.1 (Nat.le_of_lt x.2),
              filter_take_length_eq_card ex.acts _ y.1 (Nat.le_of_lt y.2)]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact ⟨Nat.lt_trans hz.1 hxy, hz.2⟩, ?_⟩
          intro hEqS
          have hMem := (Finset.ext_iff.mp hEqS x).mpr (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]; exact ⟨hxy, rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMem
          exact Nat.lt_irrefl _ hMem.1
        rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with h1 | h2
        · exact Nat.ne_of_lt (hStrict a b ma h1 ha) hEq
        · exact Nat.ne_of_gt (hStrict b a mb h2 hb) hEq
      let f : Fin acts'.length → Fin acts'.length := fun j =>
        if h : j ∈ recSet then Classical.choose (hMap j h) else j
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        have hj' : j ∈ recSet := Finset.mem_coe.mp hj
        simp only [Finset.mem_coe, f, hj', ↓reduceDIte]
        exact (Classical.choose_spec (hMap j hj')).1
      · intro j1 hj1 j2 hj2 hEq
        have hj1' : j1 ∈ recSet := Finset.mem_coe.mp hj1
        have hj2' : j2 ∈ recSet := Finset.mem_coe.mp hj2
        simp only [f, hj1', hj2', ↓reduceDIte] at hEq
        have h1 := (Classical.choose_spec (hMap j1 hj1')).2
        have h2 := (Classical.choose_spec (hMap j2 hj2')).2
        simp only [hEq] at h1
        have hReq : recvRank e ex.acts (σ.symm ⟨j1.1, hLen ▸ j1.2⟩).1 =
            recvRank e ex.acts (σ.symm ⟨j2.1, hLen ▸ j2.2⟩).1 := h1.symm.trans h2
        simp only [recSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1' hj2'
        have hAj1 := reorderActs_getElem ex.acts σ j1.1 (hLen ▸ j1.2)
        have hAj2 := reorderActs_getElem ex.acts σ j2.1 (hLen ▸ j2.2)
        cases hR1 : ex.acts[(σ.symm ⟨j1.1, hLen ▸ j1.2⟩).1] <;> rw [hAj1, hR1] at hj1' <;> try simp at hj1'
        cases hR2 : ex.acts[(σ.symm ⟨j2.1, hLen ▸ j2.2⟩).1] <;> rw [hAj2, hR2] at hj2' <;> try simp at hj2'
        rename_i e1 m1 e2 m2
        have he1 : e1 = e := hj1'.2; subst e1
        have he2 : e2 = e := hj2'.2; subst e2
        have hSymEq := hRecvRankInj _ _ m1 m2 hR1 hR2 hReq
        have hApp := congrArg σ hSymEq
        simp only [Equiv.apply_symm_apply] at hApp
        exact Fin.ext (by simpa using congrArg Fin.val hApp)
    have hFullBal := ex.fifo_balance e ⟨ex.acts.length, Nat.lt_succ_self _⟩
    simp only [List.take_length] at hFullBal
    rw [← causal_reordering_preserves_edgeRecvs hResp e,
        ← causal_reordering_preserves_edgeSends hResp e] at hFullBal
    have hSplitR : edgeRecvs e acts' = edgeRecvs e (acts'.take k) ++ edgeRecvs e (acts'.drop k) := by
      unfold edgeRecvs; rw [← List.filterMap_append, List.take_append_drop]
    have hSplitS : edgeSends e acts' = edgeSends e (acts'.take k) ++ edgeSends e (acts'.drop k) := by
      unfold edgeSends; rw [← List.filterMap_append, List.take_append_drop]
    rw [hSplitR, hSplitS] at hFullBal
    refine ⟨(edgeSends e (acts'.take k)).drop (edgeRecvs e (acts'.take k)).length, ?_⟩
    apply List.ext_getElem
    · rw [List.length_append, List.length_drop]; omega
    · intro p hp1 hp2
      by_cases hpr : p < (edgeRecvs e (acts'.take k)).length
      · rw [List.getElem_append_left hpr]
        have hL := congrArg (fun l => l[p]?) hFullBal
        have hpA : p < (edgeRecvs e (acts'.take k) ++ edgeRecvs e (acts'.drop k) ++
            ex.wireAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ e).length := by
          rw [List.length_append, List.length_append]; omega
        have hpB : p < (edgeSends e (acts'.take k) ++ edgeSends e (acts'.drop k)).length := by
          rw [List.length_append]; omega
        simp only [List.getElem?_eq_getElem hpA, List.getElem?_eq_getElem hpB, Option.some.injEq] at hL
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hpr,
            List.getElem_append_left hp2] at hL
        exact hL
      · rw [List.getElem_append_right (Nat.le_of_not_lt hpr), List.getElem_drop]
        congr 1; omega
  let states' : Fin (acts'.length + 1) → (c : Component Node Edge) → LocalState State M c := fun k c =>
    match c with
    | .inl u => origNodeState u (nodeCount u k.1)
    | .inr e => (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
  have hWireBal' : ∀ (k : Fin (acts'.length + 1)) (e : Edge),
      edgeRecvs e (acts'.take k.1) ++ ((edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length) =
      edgeSends e (acts'.take k.1) := by
    intro k e
    obtain ⟨q, hq⟩ := hPrefixEdge e k.1 (Nat.le_of_lt_succ k.2)
    have hqEq : q = (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length := by
      rw [← hq, List.drop_left]
    rw [← hqEq]; exact hq
  have hInitEq : states' 0 = ex.states 0 := by
    funext c
    cases c with
    | inl u => simp [states', nodeCount, origNodeState, FinExec.nodeAt]
    | inr e =>
      have h0 : ex.states 0 (.inr e) = [] := ex.init (.inr e)
      simp only [states', Fin.val_zero, List.take_zero, edgeSends, edgeRecvs, List.filterMap_nil,
        List.length_nil, List.drop_zero]
      exact h0.symm
  have hFinalEq : states' ⟨acts'.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ := by
    funext c
    cases c with
    | inl u =>
      simp only [states']
      have hCnt : nodeCount u acts'.length = (origNodeIdxs u).length := by
        simp only [nodeCount, List.take_length]
        have hNA := causal_reordering_preserves_nodeActs hResp u
        unfold nodeActs at hNA
        rw [hNA]
        have hL : (ex.acts.filter (fun a => decide (owner G a = u))).length = (origNodeIdxs u).length := by
          have hE : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
            apply List.ext_getElem <;> simp
          conv_lhs => rw [hE]
          rw [List.filter_map, List.length_map]; rfl
        exact hL
      rw [hCnt, hOrigFinal u]; rfl
    | inr e =>
      have hWB := hWireBal' ⟨acts'.length, Nat.lt_succ_self _⟩ e
      rw [List.take_length] at hWB
      rw [causal_reordering_preserves_edgeRecvs hResp e,
          causal_reordering_preserves_edgeSends hResp e] at hWB
      have hOrigB := ex.fifo_balance e ⟨ex.acts.length, Nat.lt_succ_self _⟩
      simp only [List.take_length] at hOrigB
      change (edgeSends e (acts'.take acts'.length)).drop (edgeRecvs e (acts'.take acts'.length)).length =
        ex.wireAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ e
      rw [List.take_length, causal_reordering_preserves_edgeRecvs hResp e,
          causal_reordering_preserves_edgeSends hResp e]
      exact List.append_cancel_left (hWB.trans hOrigB.symm)
  have hStep' : ∀ k : Fin acts'.length,
      (network P).step (states' ⟨k.1, Nat.lt_succ_of_lt k.2⟩) acts'[k.1] (states' ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
    intro k
    have hOrigStepNe : familyRole (family P) acts'[k.1] ≠ .absent := by
      have hAj := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
      rw [hAj]; exact (ex.step (σ.symm ⟨k.1, hLen ▸ k.2⟩)).1
    refine ⟨hOrigStepNe, ?_⟩
    intro c
    have hTake : acts'.take (k.1 + 1) = acts'.take k.1 ++ [acts'[k.1]] := List.take_succ_eq_append_getElem k.2
    cases c with
    | inl u =>
      have hPart := FinExec.owner_eq_iff_role_ne_absent P u acts'[k.1]
      by_cases hOw : owner G acts'[k.1] = u
      · have hR : (family P (.inl u)).role acts'[k.1] ≠ .absent := hPart.mpr hOw
        simp only [Participates, hR, ↓reduceIte]
        simp only [family, states']
        have hCntSucc : nodeCount u (k.1 + 1) = nodeCount u k.1 + 1 := by
          dsimp only [nodeCount]; rw [hTake, List.filter_append]; simp [hOw]
        rw [hCntSucc]
        obtain ⟨hlt, hMatch⟩ := hNodeMatch k u hOw
        have hStepU := hOrigStep u (nodeCount u k.1) hlt
        simp only [hMatch] at hStepU
        have hAj := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
        rwa [← hAj] at hStepU
      · have hR : (family P (.inl u)).role acts'[k.1] = .absent :=
          Classical.byContradiction fun h => hOw (hPart.mp h)
        simp only [Participates, hR, ↓reduceIte, states']
        have hCntSame : nodeCount u (k.1 + 1) = nodeCount u k.1 := by
          dsimp only [nodeCount]; rw [hTake, List.filter_append]; simp [hOw]
        rw [hCntSame]
    | inr e =>
      have hB0 := hWireBal' ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e
      have hB1 := hWireBal' ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e
      cases hA : acts'[k.1] with
      | send e' m =>
        by_cases he : e' = e
        · subst he
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
            ↓reduceIte, reduceCtorEq, states']
          refine ⟨(.send, m), rfl, ?_⟩
          have hR1 : edgeRecvs e' (acts'.take (k.1 + 1)) = edgeRecvs e' (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e' (acts'.take (k.1 + 1)) = edgeSends e' (acts'.take k.1) ++ [m] := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          dsimp only at hB0 ⊢
          rw [hR1, hS1, ← hB0, List.append_assoc, List.drop_left, List.drop_left]
          simp only [↓reduceIte]
        · simp only [Participates, family, fifo, LabeledFIFO.channel, port, he, ↓reduceIte, states']
          have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends, he]
          change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
            (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
          rw [hR1, hS1]
      | receive e' m =>
        by_cases he : e' = e
        · subst he
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
            ↓reduceIte, reduceCtorEq, states']
          refine ⟨(.receive, m), rfl, rfl, ?_⟩
          have hR1 : edgeRecvs e' (acts'.take (k.1 + 1)) = edgeRecvs e' (acts'.take k.1) ++ [m] := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e' (acts'.take (k.1 + 1)) = edgeSends e' (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          dsimp only at hB0 hB1 ⊢
          set q1 := (edgeSends e' (acts'.take (k.1 + 1))).drop (edgeRecvs e' (acts'.take (k.1 + 1))).length
          rw [hR1, hS1, List.append_assoc, List.singleton_append, ← hB0] at hB1
          exact (List.append_cancel_left hB1).symm
        · simp only [Participates, family, fifo, LabeledFIFO.channel, port, he, ↓reduceIte, states']
          have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs, he]
          have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
            (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
          rw [hR1, hS1]
      | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte, states']
        have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
          rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
        have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
          rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
        change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
          (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
        rw [hR1, hS1]
  exact ⟨⟨acts', states', hInitEq.symm ▸ ex.init, hStep'⟩, rfl, hInitEq, hFinalEq,
    causal_reordering_preserves_nodeActs hResp⟩

/-- **Logical-Time Sorting Corollary**:
Given ANY strict logical-time assignment `ltime : Fin ex.acts.length → α` into any `LinearOrder α`
such that `HB G ex.acts i j → ltime i < ltime j`, sorting `ex` by `ltime` (via `Tuple.sort`)
yields a valid causally equivalent execution of `PointToPoint.network P` with identical per-node
traces and identical final global configuration! -/
theorem logical_time_sorting_valid_execution [DecidableEq Node] [DecidableEq Edge]
    {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    {α : Type} [LinearOrder α]
    (ex : FinExec P) (ltime : Fin ex.acts.length → α)
    (hLT : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → ltime i < ltime j) :
    ∃ ex' : FinExec P,
      ex'.acts = reorderActs ex.acts (Tuple.sort ltime).symm ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      Monotone (fun k : Fin ex.acts.length => ltime ((Tuple.sort ltime) k)) := by
  have hResp : RespectsHB G ex.acts (Tuple.sort ltime).symm := by
    intro i j hHB
    have hLt := hLT i j hHB
    by_contra hNotLt
    have hLe : ((Tuple.sort ltime).symm j).1 ≤ ((Tuple.sort ltime).symm i).1 := Nat.le_of_not_lt hNotLt
    have hMono := Tuple.monotone_sort ltime hLe
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hMono
    exact not_le.mpr hLt hMono
  obtain ⟨ex', hActs, hInit, hFin, hNode⟩ := causal_reordering_valid_execution ex (Tuple.sort ltime).symm hResp
  exact ⟨ex', hActs, hInit, hFin, hNode, Tuple.monotone_sort ltime⟩

end Core

/-! ## §3. Lamport Logical Clock Transformer (`lamportNetwork`) -/

section LamportTransformer

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]

/-- Per-node state wrapped with a Lamport scalar logical clock. -/
structure ClockState (S : Type) where
  base : S
  clock : Nat

/-- Erase timestamps from a `PointToPoint.Action`. -/
def stripAction : Action Node Edge (Nat × M) Input Output Local → Action Node Edge M Input Output Local
  | .invoke i x => .invoke i x
  | .respond i y => .respond i y
  | .stop i => .stop i
  | .internal i d => .internal i d
  | .send e (_, m) => .send e m
  | .receive e (_, m) => .receive e m

omit [DecidableEq Node] [DecidableEq Edge] in
lemma stripAction_owner (G : Topology Node Edge) (a : Action Node Edge (Nat × M) Input Output Local) :
    owner G (stripAction a) = owner G a := by
  cases a <;> rfl

/-- Lamport logical clock endpoint automaton wrapping `P.process i`.
Every step at `i` increments `clock` by at least 1; `.send e (ts, m)` stamps `ts = s.clock + 1`;
`.receive e (ts, m)` sets `clock' = max s.clock ts + 1`. -/
def lamportProcess {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) (i : Node) :
    Automaton (ClockState (State i)) (Action Node Edge (Nat × M) Input Output Local) where
  role a := PointToPoint.role G (.inl i) a
  initial s := (P.process i).initial s.base ∧ s.clock = 0
  initialized := by
    obtain ⟨b0, hb0⟩ := (P.process i).initialized
    exact ⟨⟨b0, 0⟩, hb0, rfl⟩
  step s a s' :=
    match a with
    | .invoke j x =>
      j = i ∧ (P.process i).step s.base (.invoke j x) s'.base ∧ s'.clock = s.clock + 1
    | .respond j y =>
      j = i ∧ (P.process i).step s.base (.respond j y) s'.base ∧ s'.clock = s.clock + 1
    | .stop j =>
      j = i ∧ (P.process i).step s.base (.stop j) s'.base ∧ s'.clock = s.clock + 1
    | .internal j d =>
      j = i ∧ (P.process i).step s.base (.internal j d) s'.base ∧ s'.clock = s.clock + 1
    | .send e (ts, m) =>
      G.source e = i ∧ ts = s.clock + 1 ∧
      (P.process i).step s.base (.send e m) s'.base ∧ s'.clock = s.clock + 1
    | .receive e (ts, m) =>
      G.target e = i ∧
      (P.process i).step s.base (.receive e m) s'.base ∧ s'.clock = max s.clock ts + 1
  step_labeled := by
    intro s a s' hSt
    cases a with
    | invoke j x => simp [role, PointToPoint.control, listener, hSt.1]
    | respond j y => simp [role, PointToPoint.control, hSt.1]
    | stop j => simp [role, PointToPoint.control, listener, hSt.1]
    | internal j d => simp [role, PointToPoint.control, hSt.1]
    | send e p => rcases p with ⟨ts, m⟩; simp [role, PointToPoint.control, hSt.1]
    | receive e p => rcases p with ⟨ts, m⟩; simp [role, PointToPoint.control, listener, hSt.1]
  input_enabled s a hRole := by
    cases a with
    | invoke j x =>
      have hj : j = i := by simp [role, PointToPoint.control, listener] at hRole; exact hRole
      have hBaseRole : (P.process i).role (.invoke j x) = .input := by
        rw [P.interface i]; simp [role, PointToPoint.control, listener, hj]
      obtain ⟨b', hSt⟩ := (P.process i).input_enabled s.base (.invoke j x) hBaseRole
      exact ⟨⟨b', s.clock + 1⟩, hj, hSt, rfl⟩
    | stop j =>
      have hj : j = i := by simp [role, PointToPoint.control, listener] at hRole; exact hRole
      have hBaseRole : (P.process i).role (.stop j) = .input := by
        rw [P.interface i]; simp [role, PointToPoint.control, listener, hj]
      obtain ⟨b', hSt⟩ := (P.process i).input_enabled s.base (.stop j) hBaseRole
      exact ⟨⟨b', s.clock + 1⟩, hj, hSt, rfl⟩
    | receive e p =>
      rcases p with ⟨ts, m⟩
      have hj : G.target e = i := by simp [role, PointToPoint.control, listener] at hRole; exact hRole
      have hBaseRole : (P.process i).role (.receive e m) = .input := by
        rw [P.interface i]; simp [role, PointToPoint.control, listener, hj]
      obtain ⟨b', hSt⟩ := (P.process i).input_enabled s.base (.receive e m) hBaseRole
      exact ⟨⟨b', max s.clock ts + 1⟩, hj, hSt, rfl⟩
    | respond j y =>
      by_cases h : j = i <;> simp [role, PointToPoint.control, listener, h] at hRole
    | internal j d =>
      by_cases h : j = i <;> simp [role, PointToPoint.control, listener, h] at hRole
    | send e p =>
      by_cases h : G.source e = i <;> simp [role, PointToPoint.control, listener, h] at hRole

/-- Lamport-clocked `PointToPoint.Endpoints`. -/
def lamportEndpoints {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) :
    Endpoints G (fun i => ClockState (State i)) (Nat × M) Input Output Local where
  process := lamportProcess P
  interface _ _ := rfl

/-- Lamport-clocked `PointToPoint.network`. -/
noncomputable def lamportNetwork {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) :=
  PointToPoint.network (lamportEndpoints P)

/-- Projection erasing Lamport clocks and message timestamps recovers an exact execution of `P`. -/
theorem lamport_clock_projects_to_base {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) :
    ∃ exB : FinExec P, ∃ hActs : exB.acts = ex.acts.map stripAction,
      ∀ k : Fin (ex.acts.length + 1),
        (∀ u : Node, exB.nodeAt ⟨k.1, by rw [hActs, List.length_map]; exact k.2⟩ u = (ex.nodeAt k u).base) ∧
        (∀ e : Edge, exB.wireAt ⟨k.1, by rw [hActs, List.length_map]; exact k.2⟩ e = (ex.wireAt k e).map Prod.snd) := by
  let actsB := ex.acts.map stripAction
  let statesB : Fin (actsB.length + 1) → (c : Component Node Edge) → LocalState State M c := fun k c =>
    let k' : Fin (ex.acts.length + 1) := ⟨k.1, by simpa [actsB] using k.2⟩
    match c with
    | .inl u => (ex.nodeAt k' u).base
    | .inr e => (ex.wireAt k' e).map Prod.snd
  have hInitB : (network P).initial (statesB 0) := by
    intro c
    cases c with
    | inl u =>
      have h0 := ex.init (.inl u)
      exact h0.1
    | inr e =>
      have h0 : ex.wireAt 0 e = [] := ex.init (.inr e)
      simp [statesB, h0, family, fifo, LabeledFIFO.channel, SerialFIFO.channel]
  have hStepB : ∀ k : Fin actsB.length,
      (network P).step (statesB ⟨k.1, Nat.lt_succ_of_lt k.2⟩) actsB[k.1] (statesB ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
    intro k
    have hkLt : k.1 < ex.acts.length := by simpa [actsB] using k.2
    have hActK : actsB[k.1] = stripAction ex.acts[k.1] := List.getElem_map _
    have hRoleNe : familyRole (family P) actsB[k.1] ≠ .absent := by
      intro hAbs
      have hAll := (familyRole_absent_iff (A := family P) actsB[k.1]).mp hAbs
      have hOw := hAll (.inl (owner G ex.acts[k.1]))
      rw [family_role, hActK] at hOw
      cases hA : ex.acts[k.1] <;> rw [hA] at hOw <;> simp [stripAction, owner, role, PointToPoint.control, listener] at hOw
    refine ⟨hRoleNe, ?_⟩
    intro c
    cases c with
    | inl u =>
      have hStepU := ex.node_step_at ⟨k.1, hkLt⟩ u
      have hPart := FinExec.owner_eq_iff_role_ne_absent P u actsB[k.1]
      have hOwB : owner G actsB[k.1] = owner G ex.acts[k.1] := by rw [hActK, stripAction_owner]
      by_cases hOw : owner G ex.acts[k.1] = u
      · have hR : (family P (.inl u)).role actsB[k.1] ≠ .absent := hPart.mpr (hOwB.trans hOw)
        simp only [Participates, hR, ↓reduceIte]
        simp only [family, statesB, hActK]
        simp only [hOw, ↓reduceIte] at hStepU
        dsimp only [lamportEndpoints, lamportProcess] at hStepU
        cases hA : ex.acts[k.1] <;> simp only [hA] at hStepU ⊢
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.2.1
        · exact hStepU.2.1
      · have hR : (family P (.inl u)).role actsB[k.1] = .absent :=
          Classical.byContradiction fun h => hOw (hOwB.symm.trans (hPart.mp h))
        simp only [Participates, hR, ↓reduceIte, statesB]
        simp only [hOw, ↓reduceIte] at hStepU
        exact congrArg ClockState.base hStepU
    | inr e =>
      have hW := ex.wire_step_at ⟨k.1, hkLt⟩ e
      cases hA : ex.acts[k.1] with
      | send e' p =>
        rcases p with ⟨ts, m⟩
        rw [hA] at hW
        by_cases he : e' = e
        · subst he
          simp only [↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            SerialFIFO.channel, ↓reduceIte, reduceCtorEq, statesB]
          refine ⟨(.send, m), rfl, ?_⟩
          rw [hW, List.map_append]; rfl
        · simp only [he, ↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            he, ↓reduceIte, statesB]
          rw [hW]
      | receive e' p =>
        rcases p with ⟨ts, m⟩
        rw [hA] at hW
        by_cases he : e' = e
        · subst he
          simp only [↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            SerialFIFO.channel, ↓reduceIte, reduceCtorEq, statesB]
          refine ⟨(.receive, m), rfl, rfl, ?_⟩
          rw [hW, List.map_cons]
        · simp only [he, ↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            he, ↓reduceIte, statesB]
          rw [hW]
      | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
        rw [hA] at hW
        simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
          ↓reduceIte, statesB]
        rw [hW]
  exact ⟨⟨actsB, statesB, hInitB, hStepB⟩, rfl, fun k => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Event timestamp of step `k` in a Lamport-clocked execution: the clock of `owner G ex.acts[k]`
immediately after executing step `k`. -/
def eventTS {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) (k : Fin ex.acts.length) : Nat :=
  (ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ (owner G ex.acts[k.1])).clock

/-- Per-node Lamport clock monotonicity: clocks never decrease, and strictly increase at the
owning process of each step. -/
theorem lamport_clock_monotone {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) (u : Node) :
    (∀ k : Fin ex.acts.length,
      (ex.nodeAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u).clock ≤
      (ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u).clock) ∧
    (∀ k : Fin ex.acts.length, owner G ex.acts[k.1] = u →
      (ex.nodeAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u).clock <
      (ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u).clock) := by
  have hStrict : ∀ k : Fin ex.acts.length, owner G ex.acts[k.1] = u →
      (ex.nodeAt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ u).clock <
      (ex.nodeAt ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ u).clock := by
    intro k hOw
    have hSt := ex.node_step_at k u
    simp only [hOw, ↓reduceIte] at hSt
    dsimp only [lamportEndpoints, lamportProcess] at hSt
    cases hA : ex.acts[k.1] <;> simp only [hA] at hSt
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hSt.2.2.symm
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hSt.2.2.symm
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hSt.2.2.symm
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hSt.2.2.symm
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hSt.2.2.2.symm
    · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (le_max_left _ _)) hSt.2.2.symm
  refine ⟨?_, hStrict⟩
  intro k
  by_cases hOw : owner G ex.acts[k.1] = u
  · exact Nat.le_of_lt (hStrict k hOw)
  · have hSt := ex.node_step_at k u
    simp only [hOw, ↓reduceIte] at hSt
    rw [hSt]

lemma lamport_clock_le_of_le {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) (u : Node)
    {a b : Fin (ex.acts.length + 1)} (hab : a.1 ≤ b.1) :
    (ex.nodeAt a u).clock ≤ (ex.nodeAt b u).clock := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  dsimp only at hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hmLt : m < ex.acts.length := Nat.lt_of_succ_lt_succ hb
    exact le_trans (ih (Nat.lt_succ_of_lt hmLt)) ((lamport_clock_monotone ex u).1 ⟨m, hmLt⟩)

private lemma lamport_clock_respects_hbStep {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) {a b : Fin ex.acts.length}
    (hStep : HBStep G ex.acts a b) :
    eventTS ex a < eventTS ex b := by
  rcases hStep with ⟨hlt, hOwEq⟩ | ⟨_, e, ⟨tsS, mS⟩, ⟨tsR, mR⟩, hSend, hRecv, hRank⟩
  · unfold eventTS
    rw [hOwEq]
    have hLe := lamport_clock_le_of_le ex (owner G ex.acts[b.1])
      (a := ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩) (b := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hlt)
    exact Nat.lt_of_le_of_lt hLe ((lamport_clock_monotone ex _).2 b rfl)
  · obtain ⟨a', _, hSend', hRank', _⟩ := ex.fifo_matching_send hRecv
    have haEq : a = a' := by
      by_contra hNe
      have hStrict : ∀ (x y : Fin ex.acts.length) (px : Nat × M), x.1 < y.1 →
          ex.acts[x.1] = .send e px → sendRank e ex.acts x.1 < sendRank e ex.acts y.1 := by
        intro x y px hxy hx
        unfold sendRank
        rw [filter_take_length_eq_card ex.acts _ x.1 (Nat.le_of_lt x.2),
            filter_take_length_eq_card ex.acts _ y.1 (Nat.le_of_lt y.2)]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨Nat.lt_trans hz.1 hxy, hz.2⟩, ?_⟩
        intro hEqS
        have hMem := (Finset.ext_iff.mp hEqS x).mpr (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]; exact ⟨hxy, rfl⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMem
        exact Nat.lt_irrefl _ hMem.1
      rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with h1 | h2
      · exact Nat.ne_of_lt (hStrict a a' (tsS, mS) h1 hSend) (hRank.trans hRank'.symm)
      · exact Nat.ne_of_gt (hStrict a' a (tsR, mR) h2 hSend') (hRank.trans hRank'.symm)
    subst haEq
    rw [hSend] at hSend'
    injection hSend' with _ hPair
    have hTsEq : tsS = tsR := congrArg Prod.fst hPair
    have hStA := ex.node_step_at a (G.source e)
    have hOwA : owner G ex.acts[a.1] = G.source e := by rw [hSend]; rfl
    simp only [hOwA, ↓reduceIte] at hStA
    simp only [lamportEndpoints, hSend] at hStA
    have hEtsA : eventTS ex a = tsS := by
      unfold eventTS; rw [hOwA]; exact hStA.2.2.2.trans hStA.2.1.symm
    have hStB := ex.node_step_at b (G.target e)
    have hOwB : owner G ex.acts[b.1] = G.target e := by rw [hRecv]; rfl
    simp only [hOwB, ↓reduceIte] at hStB
    simp only [lamportEndpoints, hRecv] at hStB
    have hEtsB : eventTS ex b = max (ex.nodeAt ⟨b.1, Nat.lt_succ_of_lt b.2⟩ (G.target e)).clock tsR + 1 := by
      unfold eventTS; rw [hOwB]; exact hStB.2.2
    rw [hEtsA, hEtsB, hTsEq]
    exact Nat.lt_succ_of_le (le_max_right _ _)

/-- **Lamport Clock Condition (Lamport 1978, Theorem 18.2)**:
For any two events `i, j` in an execution of `lamportNetwork P`,
`HB G ex.acts i j → eventTS ex i < eventTS ex j`. -/
theorem lamport_clock_respects_hb {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) {i j : Fin ex.acts.length}
    (hHB : HB G ex.acts i j) :
    eventTS ex i < eventTS ex j := by
  induction hHB with
  | single hStep => exact lamport_clock_respects_hbStep ex hStep
  | tail _ hStep ih => exact Nat.lt_trans ih (lamport_clock_respects_hbStep ex hStep)

/-- **Lamport Total-Order Causal Reordering**:
For any `[LinearOrder Node]`, pairing `(eventTS ex k, owner G ex.acts[k])` into `Prod.Lex` yields
a strict total order on all events of `ex` that extends `HB`, and sorting `ex` by this total order
produces a valid causally equivalent execution of `lamportNetwork P`! -/
theorem lamport_total_order_reordering {G : Topology Node Edge} {State : Node → Type}
    [LinearOrder Node]
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) :
    let key : Fin ex.acts.length → Nat ×ₗ Node := fun k => toLex (eventTS ex k, owner G ex.acts[k.1])
    Function.Injective key ∧
    (∀ i j : Fin ex.acts.length, HB G ex.acts i j → key i < key j) ∧
    (∃ ex' : FinExec (lamportEndpoints P),
      ex'.acts = reorderActs ex.acts (Tuple.sort key).symm ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      StrictMono (fun k : Fin ex.acts.length => key ((Tuple.sort key) k))) := by
  intro key
  have hInj : Function.Injective key := by
    intro i j hEq
    have hTs : eventTS ex i = eventTS ex j := congrArg (fun p => (ofLex p).1) hEq
    have hOw : owner G ex.acts[i.1] = owner G ex.acts[j.1] := congrArg (fun p => (ofLex p).2) hEq
    by_contra hNe
    rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with h1 | h2
    · exact Nat.ne_of_lt (lamport_clock_respects_hb ex (Relation.TransGen.single (Or.inl ⟨h1, hOw⟩))) hTs
    · exact Nat.ne_of_gt (lamport_clock_respects_hb ex (Relation.TransGen.single (Or.inl ⟨h2, hOw.symm⟩))) hTs
  have hExt : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → key i < key j := by
    intro i j hHB
    exact Prod.Lex.left _ _ (lamport_clock_respects_hb ex hHB)
  obtain ⟨ex', hActs, hInit, hFin, hNode, hMono⟩ := logical_time_sorting_valid_execution ex key hExt
  refine ⟨hInj, hExt, ex', hActs, hInit, hFin, hNode, ?_⟩
  intro a b hab
  exact lt_of_le_of_ne (hMono (le_of_lt hab)) (fun hEq => ne_of_lt hab ((Tuple.sort key).injective (hInj hEq)))

end LamportTransformer

end DistributedAlgorithms.LogicalTime.LamportClocks
