import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint

/-!
# Chapter 19 — §19.1 and companion Termination Detection Algorithms

This module formalizes two classical asynchronous termination-detection algorithms
for the Chapter 19 reader, including the Safra companion protocol:

1. **Dijkstra–Scholten (1980) Diffusing-Computation Termination Detection (§19.1.2)**:
   - Over an arbitrary finite directed topology `G : Topology Node Edge` with a
     distinguished environment/root `root : Node`.
   - Each directed edge `e` carries a FIFO basic-message channel `basicWire e : List M`
     and a reverse FIFO acknowledgement channel `ackWire e : List Unit`.
   - `ds_credit_conservation`: exact per-edge credit conservation
     `outDeficit (G.source e) e = (basicWire e).length + inDeficit (G.target e) e + (ackWire e).length`.
   - `ds_parent_tree_invariant`: parent pointers form an acyclic spanning tree rooted
     at `root` covering every active or non-zero-deficit node.
   - `ds_termination_safety`: when `root` sets `detected = true`, every node is passive
     and every basic-message channel is empty (global quiescence).
   - `ds_message_complexity`: exact credit balance `ackSends ≤ basicSends` at every step.
   - `ds_termination_liveness`: under weak fairness of ack-sends, ack-receives, and
     root-detect, once the computation becomes basic-quiescent, `root` eventually
     detects termination (proved via a strict well-founded potential function `Φ`).

2. **Dijkstra–Feijen–van Gasteren (1983) / Safra (EWD998) Ring-Token Termination Detection (companion)**:
   - Over a ring of `n` processes (`Fin n`, `[NeZero n]`) with arbitrary asynchronous
     (even non-FIFO) basic-message delivery modeled by per-target in-flight message
     counts `wires : Fin n → Nat`.
   - `safra_count_conservation`: `∑ i : Fin n, msgCount i = ∑ i : Fin n, (wires i : Int)`.
   - `safra_ewd998_invariant`: Dijkstra–Feijen–van Gasteren / Safra three-way disjunction
     `P0 ∨ P1 ∨ P2` preserved by every basic send/receive, passivization, and token hop.
   - `safra_termination_safety`: when node `0` detects termination (white passive node `0`,
     white returning token, `tokenCount + msgCount 0 = 0`), every node is passive and
     zero basic messages are in flight.
   - `safra_termination_liveness`: under weak fairness of token moves, once the system
     is quiescent, node `0` eventually detects termination (in at most two ring passes).
-/

namespace DistributedAlgorithms.GlobalSnapshots.TerminationDetection

open DistributedAlgorithms.IOA.PointToPoint
open scoped BigOperators

/-! ## §1. Dijkstra–Scholten (1980) Diffusing-Computation Termination Detection -/

section DijkstraScholten

variable {Node Edge M : Type}
variable [DecidableEq Node] [DecidableEq Edge]

/-- Global configuration of the Dijkstra–Scholten (1980) termination-detection
    protocol over topology `G` with distinguished root `root`. -/
structure DSConfig (G : Topology Node Edge) (M : Type) where
  active : Node → Bool
  parent : Node → Option Edge
  outDeficit : Node → Edge → Nat
  inDeficit : Node → Edge → Nat
  basicWire : Edge → List M
  ackWire : Edge → List Unit
  detected : Bool
  basicSends : Nat
  ackSends : Nat

/-- Initial configuration of a diffusing computation: only `root` is active,
    all parent pointers are `none`, all deficits and channels are empty. -/
def dsInit (G : Topology Node Edge) (M : Type) (root : Node) : DSConfig G M where
  active u := decide (u = root)
  parent _ := none
  outDeficit _ _ := 0
  inDeficit _ _ := 0
  basicWire _ := []
  ackWire _ := []
  detected := false
  basicSends := 0
  ackSends := 0

/-- Actions of the Dijkstra–Scholten protocol. -/
inductive DSAction (Node Edge M : Type) where
  | sendBasic (e : Edge) (m : M)
  | recvBasic (e : Edge) (m : M)
  | goPassive (u : Node)
  | sendAck (e : Edge)
  | recvAck (e : Edge)
  | detect

/-- A node `u = G.target e` is allowed to acknowledge edge `e`:
    - `u` must have `inDeficit u e > 0`.
    - If `e` is `u`'s parent edge (`parent u = some e`), `u` may only acknowledge `e`
      as its very last action before leaving the tree: `u` must be passive, have
      zero outgoing deficit on all outgoing edges, zero incoming deficit on all
      other edges, and `inDeficit u e = 1`. -/
def dsCanSendAck {G : Topology Node Edge} (s : DSConfig G M) (e : Edge) : Prop :=
  let u := G.target e
  s.inDeficit u e > 0 ∧
  (s.parent u = some e ∧ s.inDeficit u e = 1 →
    s.active u = false ∧
    (∀ e' : Edge, s.outDeficit u e' = 0) ∧
    (∀ e' : Edge, e' ≠ e → s.inDeficit u e' = 0))

/-- Single-step transition relation of Dijkstra–Scholten. -/
inductive DSStep (G : Topology Node Edge) (root : Node) :
    DSConfig G M → DSAction Node Edge M → DSConfig G M → Prop where
  | sendBasic (s : DSConfig G M) (e : Edge) (m : M)
      (hAct : s.active (G.source e) = true) :
      DSStep G root s (.sendBasic e m)
        { s with
          outDeficit := fun u e' =>
            if u = G.source e ∧ e' = e then s.outDeficit u e' + 1 else s.outDeficit u e'
          basicWire := Function.update s.basicWire e (s.basicWire e ++ [m])
          basicSends := s.basicSends + 1 }
  | recvBasic (s : DSConfig G M) (e : Edge) (m : M) (rest : List M)
      (hWire : s.basicWire e = m :: rest) :
      DSStep G root s (.recvBasic e m)
        { s with
          active := Function.update s.active (G.target e) true
          parent :=
            if G.target e ≠ root ∧ s.parent (G.target e) = none then
              Function.update s.parent (G.target e) (some e)
            else
              s.parent
          inDeficit := fun u e' =>
            if u = G.target e ∧ e' = e then s.inDeficit u e' + 1 else s.inDeficit u e'
          basicWire := Function.update s.basicWire e rest }
  | goPassive (s : DSConfig G M) (u : Node)
      (hAct : s.active u = true) :
      DSStep G root s (.goPassive u)
        { s with active := Function.update s.active u false }
  | sendAck (s : DSConfig G M) (e : Edge)
      (hCan : dsCanSendAck s e) :
      DSStep G root s (.sendAck e)
        { s with
          parent :=
            if s.parent (G.target e) = some e ∧ s.inDeficit (G.target e) e = 1 then
              Function.update s.parent (G.target e) none
            else
              s.parent
          inDeficit := fun u e' =>
            if u = G.target e ∧ e' = e then s.inDeficit u e' - 1 else s.inDeficit u e'
          ackWire := Function.update s.ackWire e (s.ackWire e ++ [()])
          ackSends := s.ackSends + 1 }
  | recvAck (s : DSConfig G M) (e : Edge) (rest : List Unit)
      (hWire : s.ackWire e = () :: rest) :
      DSStep G root s (.recvAck e)
        { s with
          outDeficit := fun u e' =>
            if u = G.source e ∧ e' = e then s.outDeficit u e' - 1 else s.outDeficit u e'
          ackWire := Function.update s.ackWire e rest }
  | detect (s : DSConfig G M)
      (hPass : s.active root = false)
      (hOut : ∀ e : Edge, s.outDeficit root e = 0) :
      DSStep G root s .detect { s with detected := true }

/-- Reachability from `dsInit G M root` in zero or more steps. -/
def DSReach (G : Topology Node Edge) (root : Node) (s : DSConfig G M) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, DSStep G root s1 a s2) (dsInit G M root) s

/-- Direct child-to-parent edge relation in the Dijkstra–Scholten tree:
    `DSParentRel G s u p` holds iff `s.parent u = some e` with `G.source e = p`. -/
def DSParentRel (G : Topology Node Edge) (s : DSConfig G M) (u p : Node) : Prop :=
  ∃ e : Edge, s.parent u = some e ∧ G.source e = p

/-- Combined inductive invariant of Dijkstra–Scholten. -/
structure DSInv [Fintype Edge] (G : Topology Node Edge) (root : Node) (s : DSConfig G M) : Prop where
  edge_balance : ∀ e : Edge,
    s.outDeficit (G.source e) e =
      (s.basicWire e).length + s.inDeficit (G.target e) e + (s.ackWire e).length
  out_local : ∀ u e, G.source e ≠ u → s.outDeficit u e = 0
  in_local : ∀ u e, G.target e ≠ u → s.inDeficit u e = 0
  root_no_parent : s.parent root = none
  parent_valid : ∀ u e, s.parent u = some e →
    u ≠ root ∧ G.target e = u ∧ s.inDeficit u e ≥ 1
  tree_cover : ∀ u, u ≠ root →
    (s.active u = true ∨ (∃ e, s.outDeficit u e > 0) ∨ (∃ e, s.inDeficit u e > 0)) →
    (s.parent u).isSome
  parent_acyclic : ∀ u : Node, ¬ Relation.TransGen (DSParentRel G s) u u
  msg_balance :
    s.ackSends + (∑ e : Edge, ((s.basicWire e).length + s.inDeficit (G.target e) e)) = s.basicSends
  detect_sound : s.detected = true →
    (∀ u : Node, s.active u = false) ∧ (∀ e : Edge, s.basicWire e = [])

omit [DecidableEq Edge] in
private lemma dsInv_init [Fintype Edge] (G : Topology Node Edge) (root : Node) :
    DSInv G root (dsInit G M root) where
  edge_balance _ := by simp [dsInit]
  out_local _ _ _ := rfl
  in_local _ _ _ := rfl
  root_no_parent := rfl
  parent_valid _ _ h := by simp [dsInit] at h
  tree_cover u hu h := by
    rcases h with hA | ⟨e, hO⟩ | ⟨e, hI⟩
    · simp [dsInit, hu] at hA
    · simp [dsInit] at hO
    · simp [dsInit] at hI
  parent_acyclic u h := by
    cases h with
    | single h1 => obtain ⟨e, he, _⟩ := h1; simp [dsInit] at he
    | tail _ h1 => obtain ⟨e, he, _⟩ := h1; simp [dsInit] at he
  msg_balance := by simp [dsInit]
  detect_sound h := by simp [dsInit] at h

omit [DecidableEq Node] in
private lemma transGen_acyclic_of_sub
    {R R' : Node → Node → Prop}
    (hAcyc : ∀ u, ¬ Relation.TransGen R u u)
    (hSub : ∀ x y, R' x y → R x y) :
    ∀ u, ¬ Relation.TransGen R' u u := by
  have hLift : ∀ a b, Relation.TransGen R' a b → Relation.TransGen R a b := by
    intro a b h
    induction h with
    | single h1 => exact Relation.TransGen.single (hSub _ _ h1)
    | tail _ h1 ih => exact Relation.TransGen.tail ih (hSub _ _ h1)
  exact fun u h => hAcyc u (hLift u u h)

private lemma transGen_acyclic_of_add_leaf
    {R R' : Node → Node → Prop} {u0 p0 : Node}
    (hAcyc : ∀ u, ¬ Relation.TransGen R u u)
    (hNoIn : ∀ v, ¬ R v u0)
    (hNe : p0 ≠ u0)
    (hSub : ∀ x y, R' x y → R x y ∨ (x = u0 ∧ y = p0)) :
    ∀ u, ¬ Relation.TransGen R' u u := by
  have hNoTarget : ∀ a b, Relation.TransGen R' a b → b ≠ u0 := by
    intro a b h
    cases h with
    | single h1 =>
      rcases hSub _ _ h1 with hR | ⟨_, rfl⟩
      · intro hEq; subst hEq; exact hNoIn a hR
      · exact hNe
    | tail _ h1 =>
      rcases hSub _ _ h1 with hR | ⟨_, rfl⟩
      · intro hEq; subst hEq; exact hNoIn _ hR
      · exact hNe
  have hAvoidU0 : ∀ a b, Relation.TransGen R' a b → a ≠ u0 → Relation.TransGen R a b := by
    intro a b h
    induction h with
    | single h1 =>
      intro ha
      rcases hSub _ _ h1 with hR | ⟨rfl, _⟩
      · exact Relation.TransGen.single hR
      · exact absurd rfl ha
    | @tail c d hAC hCD ih =>
      intro ha
      have hcNe : c ≠ u0 := hNoTarget a c hAC
      rcases hSub c d hCD with hR | ⟨rfl, _⟩
      · exact Relation.TransGen.tail (ih ha) hR
      · exact absurd rfl hcNe
  intro u hCycle
  by_cases hu : u = u0
  · subst hu; exact hNoTarget u u hCycle rfl
  · exact hAcyc u (hAvoidU0 u u hCycle hu)

omit [DecidableEq Node] in
/-- On any finite node set, an acyclic relation admits a maximal (sink) element
    in any nonempty finite subset `S`. Here we use it to find either a direct child
    of `root` (for safety) or a leaf of the parent tree (for liveness). -/
private lemma exists_parent_max [Fintype Node]
    {R : Node → Node → Prop}
    (hAcyc : ∀ u, ¬ Relation.TransGen R u u)
    (S : Finset Node) (hNE : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, ¬ R u v := by
  classical
  -- Induction on `S.card`? Even cleaner: pick `u ∈ S` maximizing the size of
  -- `{w ∈ S | Relation.TransGen R u w}`? Or minimizing!
  -- Actually, pick `u ∈ S` minimizing `({w ∈ S | Relation.TransGen R u w}).card`!
  let reachCnt : Node → Nat := fun u => (S.filter (fun w => Relation.TransGen R u w)).card
  obtain ⟨u, huS, hMin⟩ := Finset.exists_min_image S reachCnt hNE
  refine ⟨u, huS, ?_⟩
  intro v hvS hRuv
  have hSub : S.filter (fun w => Relation.TransGen R v w) ⊂
      S.filter (fun w => Relation.TransGen R u w) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, Relation.TransGen.head hRuv hw.2⟩
    · intro hEq
      have hvIn : v ∈ S.filter (fun w => Relation.TransGen R u w) := by
        simp only [Finset.mem_filter]
        exact ⟨hvS, Relation.TransGen.single hRuv⟩
      rw [← hEq] at hvIn
      simp only [Finset.mem_filter] at hvIn
      exact hAcyc v hvIn.2
  have hLt : reachCnt v < reachCnt u := Finset.card_lt_card hSub
  have hLe : reachCnt u ≤ reachCnt v := hMin v hvS
  omega

omit [DecidableEq Edge] in
/-- Key safety lemma: if `DSInv` holds and `root` is passive with zero outgoing
    deficit on every edge, then NO node has a parent, every node is passive, and
    every basic channel is empty. -/
private lemma ds_quiescent_of_root_idle [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hInv : DSInv G root s)
    (hPass : s.active root = false)
    (hOut : ∀ e : Edge, s.outDeficit root e = 0) :
    (∀ u : Node, s.active u = false) ∧ (∀ e : Edge, s.basicWire e = []) := by
  classical
  -- First show no node has a parent!
  have hNoPar : ∀ u : Node, s.parent u = none := by
    by_contra hEx
    push Not at hEx
    let S : Finset Node := Finset.univ.filter (fun u => (s.parent u).isSome)
    have hSNE : S.Nonempty := by
      obtain ⟨u, hu⟩ := hEx
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      cases hp : s.parent u with
      | none => exact absurd hp hu
      | some _ => rfl
    obtain ⟨u, huS, hMax⟩ := exists_parent_max hInv.parent_acyclic S hSNE
    have huSome : (s.parent u).isSome := (Finset.mem_filter.mp huS).2
    cases hp : s.parent u with
    | none => rw [hp] at huSome; simp at huSome
    | some e =>
      obtain ⟨_, hTgt, hInPos⟩ := hInv.parent_valid u e hp
      have hBal := hInv.edge_balance e
      rw [hTgt] at hBal
      have hSrcOutPos : s.outDeficit (G.source e) e > 0 := by omega
      by_cases hSrcRoot : G.source e = root
      · rw [hSrcRoot, hOut e] at hSrcOutPos; omega
      · have hSrcSome : (s.parent (G.source e)).isSome :=
          hInv.tree_cover (G.source e) hSrcRoot (Or.inr (Or.inl ⟨e, hSrcOutPos⟩))
        have hSrcInS : G.source e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSrcSome⟩
        exact hMax (G.source e) hSrcInS ⟨e, hp, rfl⟩
  -- Hence every node is passive and has zero outgoing deficit!
  have hAllPass : ∀ u : Node, s.active u = false := by
    intro u
    by_cases hu : u = root
    · subst hu; exact hPass
    · cases hA : s.active u with
      | false => rfl
      | true =>
        have hSome := hInv.tree_cover u hu (Or.inl hA)
        rw [hNoPar u] at hSome; simp at hSome
  have hAllOutZero : ∀ u e, s.outDeficit u e = 0 := by
    intro u e
    by_cases hu : u = root
    · subst hu; exact hOut e
    · by_contra hPos
      have hSome := hInv.tree_cover u hu (Or.inr (Or.inl ⟨e, Nat.pos_of_ne_zero hPos⟩))
      rw [hNoPar u] at hSome; simp at hSome
  refine ⟨hAllPass, fun e => ?_⟩
  have hBal := hInv.edge_balance e
  rw [hAllOutZero (G.source e) e] at hBal
  have hLen0 : (s.basicWire e).length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero hLen0

private lemma dsInv_step [Fintype Node] [Fintype Edge] {G : Topology Node Edge} {root : Node}
    {s s' : DSConfig G M} {a : DSAction Node Edge M}
    (hInv : DSInv G root s) (hStep : DSStep G root s a s') :
    DSInv G root s' := by
  cases hStep with
  | sendBasic e m hAct =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e'
      by_cases he : e' = e
      · subst he; have hB := hInv.edge_balance e'; simp [Function.update, hB]; omega
      · have hB := hInv.edge_balance e'; simp [Function.update, he, hB]
    · intro u e' hSrc
      have hL := hInv.out_local u e' hSrc
      by_cases h1 : u = G.source e ∧ e' = e
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hSrc
      · simp [h1, hL]
    · exact hInv.in_local
    · exact hInv.root_no_parent
    · exact hInv.parent_valid
    · intro u hu hC
      rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
      · exact hInv.tree_cover u hu (Or.inl hA)
      · by_cases h1 : u = G.source e ∧ e' = e
        · rcases h1 with ⟨rfl, rfl⟩; exact hInv.tree_cover _ hu (Or.inl hAct)
        · simp [h1] at hO; exact hInv.tree_cover u hu (Or.inr (Or.inl ⟨e', hO⟩))
      · exact hInv.tree_cover u hu (Or.inr (Or.inr ⟨e', hI⟩))
    · exact hInv.parent_acyclic
    · have hSum : (∑ e' : Edge, ((Function.update s.basicWire e (s.basicWire e ++ [m]) e').length +
          s.inDeficit (G.target e') e')) =
          (∑ e' : Edge, ((s.basicWire e').length + s.inDeficit (G.target e') e')) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
        have hRest : ∑ x ∈ Finset.univ.erase e,
            ((Function.update s.basicWire e (s.basicWire e ++ [m]) x).length + s.inDeficit (G.target x) x) =
            ∑ x ∈ Finset.univ.erase e, ((s.basicWire x).length + s.inDeficit (G.target x) x) := by
          apply Finset.sum_congr rfl; intro x hx
          have hne : x ≠ e := (Finset.mem_erase.mp hx).1
          simp [Function.update, hne]
        rw [hRest]; simp [Function.update]; omega
      dsimp only
      rw [hSum, ← hInv.msg_balance]; omega
    · intro hDet
      obtain ⟨hAllP, _⟩ := hInv.detect_sound hDet
      exact absurd hAct (by simp [hAllP (G.source e)])
  | recvBasic e m rest hWire =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e'
      by_cases he : e' = e
      · subst he
        have hB := hInv.edge_balance e'
        rw [hWire, List.length_cons] at hB
        simp [Function.update]; omega
      · have hB := hInv.edge_balance e'
        simp [Function.update, he, hB]
    · exact hInv.out_local
    · intro u e' hTgt
      have hL := hInv.in_local u e' hTgt
      by_cases h1 : u = G.target e ∧ e' = e
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hTgt
      · simp [h1, hL]
    · dsimp only
      split_ifs with hC
      · rw [Function.update_of_ne (Ne.symm hC.1)]; exact hInv.root_no_parent
      · exact hInv.root_no_parent
    · intro u e' hPar
      dsimp only at hPar ⊢
      split_ifs at hPar with hC
      · by_cases hu : u = G.target e
        · subst hu
          rw [Function.update_self] at hPar
          cases hPar
          exact ⟨hC.1, rfl, by simp⟩
        · rw [Function.update_of_ne hu] at hPar
          obtain ⟨h1, h2, h3⟩ := hInv.parent_valid u e' hPar
          refine ⟨h1, h2, ?_⟩
          have hNot : ¬ (u = G.target e ∧ e' = e) := fun h => hu h.1
          simp [hNot, h3]
      · obtain ⟨h1, h2, h3⟩ := hInv.parent_valid u e' hPar
        refine ⟨h1, h2, ?_⟩
        by_cases h1' : u = G.target e ∧ e' = e
        · simp [h1']
        · simp [h1', h3]
    · intro u hu hC
      dsimp only
      by_cases huT : u = G.target e
      · subst huT
        split_ifs with hCond
        · simp [Function.update]
        · cases hp : s.parent (G.target e) with
          | none => exact absurd ⟨hu, hp⟩ hCond
          | some _ => rfl
      · have hOld : s.active u = true ∨ (∃ e', s.outDeficit u e' > 0) ∨ (∃ e', s.inDeficit u e' > 0) := by
          rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
          · dsimp only at hA; rw [Function.update_of_ne huT] at hA; exact Or.inl hA
          · exact Or.inr (Or.inl ⟨e', hO⟩)
          · have hNot : ¬ (u = G.target e ∧ e' = e) := fun h => huT h.1
            simp [hNot] at hI; exact Or.inr (Or.inr ⟨e', hI⟩)
        have hSome := hInv.tree_cover u hu hOld
        split_ifs with hCond
        · rw [Function.update_of_ne huT]; exact hSome
        · exact hSome
    · split_ifs with hCond
      · obtain ⟨hTgtNeRoot, hParNone⟩ := hCond
        have hNoOut : ∀ e', s.outDeficit (G.target e) e' = 0 := by
          intro e'
          by_contra hPos
          have hSome := hInv.tree_cover (G.target e) hTgtNeRoot (Or.inr (Or.inl ⟨e', Nat.pos_of_ne_zero hPos⟩))
          rw [hParNone] at hSome; simp at hSome
        have hNoIn : ∀ v, ¬ DSParentRel G s v (G.target e) := by
          intro v ⟨e', hParV, hSrcV⟩
          obtain ⟨_, hTgtV, hInPos⟩ := hInv.parent_valid v e' hParV
          have hBal := hInv.edge_balance e'
          rw [hSrcV, hTgtV, hNoOut e'] at hBal
          omega
        have hSrcNeTgt : G.source e ≠ G.target e := by
          intro hEq
          have hBal := hInv.edge_balance e
          rw [hEq, hWire, List.length_cons, hNoOut e] at hBal
          omega
        refine transGen_acyclic_of_add_leaf hInv.parent_acyclic hNoIn hSrcNeTgt ?_
        intro x y ⟨e', hParX, hSrcX⟩
        dsimp only at hParX
        by_cases hx : x = G.target e
        · subst hx
          rw [Function.update_self] at hParX; cases hParX
          exact Or.inr ⟨rfl, hSrcX.symm⟩
        · rw [Function.update_of_ne hx] at hParX
          exact Or.inl ⟨e', hParX, hSrcX⟩
      · exact hInv.parent_acyclic
    · have hSum : (∑ e' : Edge, ((Function.update s.basicWire e rest e').length +
          (if G.target e' = G.target e ∧ e' = e then s.inDeficit (G.target e') e' + 1
           else s.inDeficit (G.target e') e'))) =
          ∑ e' : Edge, ((s.basicWire e').length + s.inDeficit (G.target e') e') := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
        have hRest : ∑ x ∈ Finset.univ.erase e,
            ((Function.update s.basicWire e rest x).length +
              (if G.target x = G.target e ∧ x = e then s.inDeficit (G.target x) x + 1
               else s.inDeficit (G.target x) x)) =
            ∑ x ∈ Finset.univ.erase e, ((s.basicWire x).length + s.inDeficit (G.target x) x) := by
          apply Finset.sum_congr rfl; intro x hx
          have hne : x ≠ e := (Finset.mem_erase.mp hx).1
          simp [Function.update, hne]
        rw [hRest, hWire, List.length_cons]; simp [Function.update]; omega
      dsimp only
      rw [hSum, hInv.msg_balance]
    · intro hDet
      obtain ⟨_, hEmpty⟩ := hInv.detect_sound hDet
      rw [hEmpty e] at hWire; cases hWire
  | goPassive u _ =>
    refine ⟨hInv.edge_balance, hInv.out_local, hInv.in_local, hInv.root_no_parent, hInv.parent_valid, ?_, hInv.parent_acyclic, hInv.msg_balance, ?_⟩
    · intro v hv hC
      rcases hC with hA | hO | hI
      · dsimp only at hA
        by_cases hvu : v = u
        · subst hvu; simp [Function.update] at hA
        · rw [Function.update_of_ne hvu] at hA; exact hInv.tree_cover v hv (Or.inl hA)
      · exact hInv.tree_cover v hv (Or.inr (Or.inl hO))
      · exact hInv.tree_cover v hv (Or.inr (Or.inr hI))
    · intro hDet
      obtain ⟨hAllP, hEmpty⟩ := hInv.detect_sound hDet
      refine ⟨fun v => ?_, hEmpty⟩
      dsimp only
      by_cases hvu : v = u
      · subst hvu; simp [Function.update]
      · rw [Function.update_of_ne hvu]; exact hAllP v
  | sendAck e hCan =>
    obtain ⟨hInPos, hParRule⟩ := hCan
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e'
      by_cases he : e' = e
      · subst he; have hB := hInv.edge_balance e'; simp [Function.update]; omega
      · have hB := hInv.edge_balance e'; simp [Function.update, he, hB]
    · exact hInv.out_local
    · intro u e' hTgt
      have hL := hInv.in_local u e' hTgt
      by_cases h1 : u = G.target e ∧ e' = e
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hTgt
      · simp [h1, hL]
    · dsimp only
      split_ifs with hP
      · by_cases hr : root = G.target e
        · subst hr; simp [Function.update]
        · rw [Function.update_of_ne hr]; exact hInv.root_no_parent
      · exact hInv.root_no_parent
    · intro u e' hPar
      dsimp only at hPar ⊢
      split_ifs at hPar with hP
      · by_cases hu : u = G.target e
        · subst hu; simp [Function.update] at hPar
        · rw [Function.update_of_ne hu] at hPar
          obtain ⟨h1, h2, h3⟩ := hInv.parent_valid u e' hPar
          have hNot : ¬ (u = G.target e ∧ e' = e) := fun h => hu h.1
          exact ⟨h1, h2, by simp [hNot, h3]⟩
      · obtain ⟨h1, h2, h3⟩ := hInv.parent_valid u e' hPar
        refine ⟨h1, h2, ?_⟩
        by_cases h1' : u = G.target e ∧ e' = e
        · rcases h1' with ⟨rfl, rfl⟩
          have hNe1 : s.inDeficit (G.target e') e' ≠ 1 := fun hEq1 => hP ⟨hPar, hEq1⟩
          simp; omega
        · simp [h1', h3]
    · intro u hu hC
      dsimp only
      split_ifs with hP
      · by_cases huT : u = G.target e
        · subst huT
          obtain ⟨hPass, hZeroOut, hZeroOtherIn⟩ := hParRule hP
          rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
          · exact absurd hA (by simp [hPass])
          · exact absurd hO (by simp [hZeroOut e'])
          · by_cases he' : e' = e
            · subst he'; simp [hP.2] at hI
            · simp [he', hZeroOtherIn e' he'] at hI
        · rw [Function.update_of_ne huT]
          rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
          · exact hInv.tree_cover u hu (Or.inl hA)
          · exact hInv.tree_cover u hu (Or.inr (Or.inl ⟨e', hO⟩))
          · have hNot : ¬ (u = G.target e ∧ e' = e) := fun h => huT h.1
            simp [hNot] at hI; exact hInv.tree_cover u hu (Or.inr (Or.inr ⟨e', hI⟩))
      · rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
        · exact hInv.tree_cover u hu (Or.inl hA)
        · exact hInv.tree_cover u hu (Or.inr (Or.inl ⟨e', hO⟩))
        · by_cases h1 : u = G.target e ∧ e' = e
          · rcases h1 with ⟨rfl, rfl⟩; exact hInv.tree_cover _ hu (Or.inr (Or.inr ⟨e', hInPos⟩))
          · simp [h1] at hI; exact hInv.tree_cover u hu (Or.inr (Or.inr ⟨e', hI⟩))
    · split_ifs with hP
      · refine transGen_acyclic_of_sub hInv.parent_acyclic ?_
        intro x y ⟨e', hParX, hSrcX⟩
        dsimp only at hParX
        by_cases hx : x = G.target e
        · subst hx; simp [Function.update] at hParX
        · rw [Function.update_of_ne hx] at hParX; exact ⟨e', hParX, hSrcX⟩
      · exact hInv.parent_acyclic
    · have hSum : (∑ e' : Edge, ((s.basicWire e').length +
          (if G.target e' = G.target e ∧ e' = e then s.inDeficit (G.target e') e' - 1
           else s.inDeficit (G.target e') e'))) + 1 =
          ∑ e' : Edge, ((s.basicWire e').length + s.inDeficit (G.target e') e') := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
        have hRest : ∑ x ∈ Finset.univ.erase e,
            ((s.basicWire x).length +
              (if G.target x = G.target e ∧ x = e then s.inDeficit (G.target x) x - 1
               else s.inDeficit (G.target x) x)) =
            ∑ x ∈ Finset.univ.erase e, ((s.basicWire x).length + s.inDeficit (G.target x) x) := by
          apply Finset.sum_congr rfl; intro x hx
          have hne : x ≠ e := (Finset.mem_erase.mp hx).1
          simp [hne]
        rw [hRest]; simp; omega
      have hMB := hInv.msg_balance
      dsimp only; omega
    · exact hInv.detect_sound
  | recvAck e rest hWire =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e'
      by_cases he : e' = e
      · subst he
        have hB := hInv.edge_balance e'
        rw [hWire, List.length_cons] at hB
        simp [Function.update]; omega
      · have hB := hInv.edge_balance e'
        simp [Function.update, he, hB]
    · intro u e' hSrc
      have hL := hInv.out_local u e' hSrc
      by_cases h1 : u = G.source e ∧ e' = e
      · rcases h1 with ⟨rfl, rfl⟩; exact absurd rfl hSrc
      · simp [h1, hL]
    · exact hInv.in_local
    · exact hInv.root_no_parent
    · exact hInv.parent_valid
    · intro u hu hC
      rcases hC with hA | ⟨e', hO⟩ | ⟨e', hI⟩
      · exact hInv.tree_cover u hu (Or.inl hA)
      · by_cases h1 : u = G.source e ∧ e' = e
        · rcases h1 with ⟨rfl, rfl⟩; simp at hO; exact hInv.tree_cover _ hu (Or.inr (Or.inl ⟨e', by omega⟩))
        · simp [h1] at hO; exact hInv.tree_cover u hu (Or.inr (Or.inl ⟨e', hO⟩))
      · exact hInv.tree_cover u hu (Or.inr (Or.inr ⟨e', hI⟩))
    · exact hInv.parent_acyclic
    · exact hInv.msg_balance
    · exact hInv.detect_sound
  | detect hPass hOut =>
    have hQ := ds_quiescent_of_root_idle hInv hPass hOut
    exact ⟨hInv.edge_balance, hInv.out_local, hInv.in_local, hInv.root_no_parent,
      hInv.parent_valid, hInv.tree_cover, hInv.parent_acyclic, hInv.msg_balance,
      fun _ => hQ⟩

private lemma dsInv_reach [Fintype Node] [Fintype Edge] {G : Topology Node Edge} {root : Node}
    {s : DSConfig G M} (hReach : DSReach G root s) : DSInv G root s := by
  induction hReach with
  | refl => exact dsInv_init G root
  | tail _ hStep ih =>
    obtain ⟨_, hS⟩ := hStep
    exact dsInv_step ih hS

/-- **Dijkstra–Scholten Credit Conservation**:
    In every reachable configuration, every edge `e` satisfies
    `outDeficit (G.source e) e = (basicWire e).length + inDeficit (G.target e) e + (ackWire e).length`. -/
theorem ds_credit_conservation [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) (e : Edge) :
    s.outDeficit (G.source e) e =
      (s.basicWire e).length + s.inDeficit (G.target e) e + (s.ackWire e).length :=
  (dsInv_reach hReach).edge_balance e

/-- **Dijkstra–Scholten Spanning-Tree Invariant**:
    In every reachable configuration, `root` has no parent, every active or
    non-zero-deficit non-root node has a valid parent edge with positive incoming
    deficit, and the parent pointers are strictly acyclic. -/
theorem ds_parent_tree_invariant [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) :
    s.parent root = none ∧
    (∀ u, u ≠ root →
      (s.active u = true ∨ (∃ e, s.outDeficit u e > 0) ∨ (∃ e, s.inDeficit u e > 0)) →
      (s.parent u).isSome) ∧
    (∀ u : Node, ¬ Relation.TransGen (DSParentRel G s) u u) := by
  have hInv := dsInv_reach hReach
  exact ⟨hInv.root_no_parent, hInv.tree_cover, hInv.parent_acyclic⟩

/-- **Dijkstra–Scholten Termination Safety (Lynch §19.1.2)**:
    Whenever `root` sets `detected = true` in a reachable configuration, the
    diffusing computation is globally quiescent: every node is passive and every
    basic-message channel is empty. -/
theorem ds_termination_safety [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) (hDet : s.detected = true) :
    (∀ u : Node, s.active u = false) ∧ (∀ e : Edge, s.basicWire e = []) :=
  (dsInv_reach hReach).detect_sound hDet

/-- **Dijkstra–Scholten Message Complexity**:
    In every reachable configuration, the number of acknowledgement messages sent
    never exceeds the number of basic messages sent (`ackSends ≤ basicSends`). -/
theorem ds_message_complexity [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) :
    s.ackSends ≤ s.basicSends := by
  have hBal := (dsInv_reach hReach).msg_balance
  omega

/-- Infinite weakly fair execution of Dijkstra–Scholten. -/
structure DSFairRun (G : Topology Node Edge) (M : Type) (root : Node) where
  state : Nat → DSConfig G M
  act : Nat → DSAction Node Edge M
  init : state 0 = dsInit G M root
  step : ∀ k, DSStep G root (state k) (act k) (state (k + 1))
  fair_sendAck : ∀ (e : Edge) (k : Nat),
    (∀ j ≥ k, dsCanSendAck (state j) e) → ∃ j ≥ k, act j = .sendAck e
  fair_recvAck : ∀ (e : Edge) (k : Nat),
    (∀ j ≥ k, (state j).ackWire e ≠ []) → ∃ j ≥ k, act j = .recvAck e
  fair_detect : ∀ (k : Nat),
    (∀ j ≥ k, (state j).active root = false ∧ ∀ e, (state j).outDeficit root e = 0) →
    ∃ j ≥ k, act j = .detect

private lemma dsFairRun_reach {G : Topology Node Edge} {root : Node}
    (r : DSFairRun G M root) (k : Nat) :
    DSReach G root (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact Relation.ReflTransGen.refl
  | succ m ih => exact Relation.ReflTransGen.tail ih ⟨r.act m, r.step m⟩

private lemma ds_basic_quiescent_stable
    {G : Topology Node Edge} {root : Node} {s s' : DSConfig G M} {a : DSAction Node Edge M}
    (hStep : DSStep G root s a s')
    (hPass : ∀ u, s.active u = false) (hEmpty : ∀ e, s.basicWire e = []) :
    (∀ u, s'.active u = false) ∧ (∀ e, s'.basicWire e = []) := by
  cases hStep with
  | sendBasic e _ hAct => exact absurd hAct (by simp [hPass (G.source e)])
  | recvBasic e _ _ hWire => rw [hEmpty e] at hWire; cases hWire
  | goPassive u hAct => exact absurd hAct (by simp [hPass u])
  | sendAck _ _ => exact ⟨hPass, hEmpty⟩
  | recvAck _ _ _ => exact ⟨hPass, hEmpty⟩
  | detect _ _ => exact ⟨hPass, hEmpty⟩

/-- Potential function for Dijkstra–Scholten liveness once basic-quiescent:
    `Φ(s) = ∑ e, (2 * inDeficit (G.target e) e + (ackWire e).length)`. -/
private def dsPotential [Fintype Edge] (G : Topology Node Edge) (s : DSConfig G M) : Nat :=
  ∑ e : Edge, (2 * s.inDeficit (G.target e) e + (s.ackWire e).length)

private lemma dsPotential_step_quiescent [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s s' : DSConfig G M} {a : DSAction Node Edge M}
    (hStep : DSStep G root s a s')
    (hPass : ∀ u, s.active u = false) (hEmpty : ∀ e, s.basicWire e = []) :
    dsPotential G s' ≤ dsPotential G s ∧
    ((∃ e, a = .sendAck e ∨ a = .recvAck e) → dsPotential G s' < dsPotential G s) := by
  cases hStep with
  | sendBasic e _ hAct => exact absurd hAct (by simp [hPass (G.source e)])
  | recvBasic e _ _ hWire => rw [hEmpty e] at hWire; cases hWire
  | goPassive u hAct => exact absurd hAct (by simp [hPass u])
  | sendAck e hCan =>
    have hInPos : s.inDeficit (G.target e) e > 0 := hCan.1
    have hEq : dsPotential G { s with
        parent := if s.parent (G.target e) = some e ∧ s.inDeficit (G.target e) e = 1 then Function.update s.parent (G.target e) none else s.parent
        inDeficit := fun u e' => if u = G.target e ∧ e' = e then s.inDeficit u e' - 1 else s.inDeficit u e'
        ackWire := Function.update s.ackWire e (s.ackWire e ++ [()])
        ackSends := s.ackSends + 1 } + 1 = dsPotential G s := by
      unfold dsPotential
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      have hRest : ∑ x ∈ Finset.univ.erase e,
          (2 * (if G.target x = G.target e ∧ x = e then s.inDeficit (G.target x) x - 1
                else s.inDeficit (G.target x) x) +
            (Function.update s.ackWire e (s.ackWire e ++ [()]) x).length) =
          ∑ x ∈ Finset.univ.erase e,
          (2 * s.inDeficit (G.target x) x + (s.ackWire x).length) := by
        apply Finset.sum_congr rfl; intro x hx
        have hne : x ≠ e := (Finset.mem_erase.mp hx).1
        simp [Function.update, hne]
      rw [hRest]; simp [Function.update]; omega
    exact ⟨by omega, fun _ => by omega⟩
  | recvAck e rest hWire =>
    have hEq : dsPotential G { s with
        outDeficit := fun u e' => if u = G.source e ∧ e' = e then s.outDeficit u e' - 1 else s.outDeficit u e'
        ackWire := Function.update s.ackWire e rest } + 1 = dsPotential G s := by
      unfold dsPotential
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      have hRest : ∑ x ∈ Finset.univ.erase e,
          (2 * s.inDeficit (G.target x) x + (Function.update s.ackWire e rest x).length) =
          ∑ x ∈ Finset.univ.erase e,
          (2 * s.inDeficit (G.target x) x + (s.ackWire x).length) := by
        apply Finset.sum_congr rfl; intro x hx
        have hne : x ≠ e := (Finset.mem_erase.mp hx).1
        simp [Function.update, hne]
      rw [hRest, hWire, List.length_cons]; simp [Function.update]; omega
    exact ⟨by omega, fun _ => by omega⟩
  | detect _ _ =>
    exact ⟨le_rfl, fun ⟨_, h⟩ => by rcases h with h1 | h1 <;> cases h1⟩

/-- **Dijkstra–Scholten Termination Liveness (Lynch §19.1.2)**:
    In any weakly fair run `r`, once the underlying diffusing computation is
    basic-quiescent at step `k0` (all nodes passive and all basic wires empty),
    `root` eventually sets `detected = true`. -/
theorem ds_termination_liveness [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node}
    (r : DSFairRun G M root) (k0 : Nat)
    (hPass0 : ∀ u, (r.state k0).active u = false)
    (hEmpty0 : ∀ e, (r.state k0).basicWire e = []) :
    ∃ K ≥ k0, (r.state K).detected = true := by
  classical
  -- Basic quiescence persists for all `j ≥ k0`.
  have hQAll : ∀ j ≥ k0, (∀ u, (r.state j).active u = false) ∧ (∀ e, (r.state j).basicWire e = []) := by
    intro j hj
    induction j with
    | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hPass0, hEmpty0⟩
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hLt
      · exact ⟨hPass0, hEmpty0⟩
      · obtain ⟨hP, hE⟩ := ih (Nat.lt_succ_iff.mp hLt)
        exact ds_basic_quiescent_stable (r.step m) hP hE
  -- Potential is non-increasing after `k0`.
  have hPotMono : ∀ k1 k2, k0 ≤ k1 → k1 ≤ k2 → dsPotential G (r.state k2) ≤ dsPotential G (r.state k1) := by
    intro k1 k2 hk1 hk12
    induction k2 with
    | zero => have : k1 = 0 := Nat.le_zero.mp hk12; subst this; exact le_rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hk12 with rfl | hLt
      · exact le_rfl
      · have h1 := ih (Nat.lt_succ_iff.mp hLt)
        obtain ⟨hP, hE⟩ := hQAll m (le_trans hk1 (Nat.lt_succ_iff.mp hLt))
        have h2 := (dsPotential_step_quiescent (r.step m) hP hE).1
        exact le_trans h2 h1
  -- Strong induction on `p = dsPotential G (r.state k)` shows `∃ k1 ≥ k0, dsPotential G (r.state k1) = 0`.
  have hReachZero : ∀ p, ∀ k ≥ k0, dsPotential G (r.state k) = p →
      ∃ k1 ≥ k, dsPotential G (r.state k1) = 0 := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro k hk hp
      by_cases hp0 : p = 0
      · exact ⟨k, le_rfl, by omega⟩
      · -- Since `dsPotential (r.state k) > 0`, show some `.sendAck` or `.recvAck` occurs at `j ≥ k`.
        have hExAckStep : ∃ j ≥ k, ∃ e, r.act j = .sendAck e ∨ r.act j = .recvAck e := by
          by_contra hNo
          -- If no `sendAck` or `recvAck` occurs after `k`, then `inDeficit`, `outDeficit`,
          -- `parent`, and `ackWire` are completely frozen for all `j ≥ k`!
          have hFrozen : ∀ j ≥ k,
              (r.state j).inDeficit = (r.state k).inDeficit ∧
              (r.state j).outDeficit = (r.state k).outDeficit ∧
              (r.state j).parent = (r.state k).parent ∧
              (r.state j).ackWire = (r.state k).ackWire := by
            intro j hj
            induction j with
            | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact ⟨rfl, rfl, rfl, rfl⟩
            | succ m ihm =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact ⟨rfl, rfl, rfl, rfl⟩
              · obtain ⟨hI, hO, hP, hW⟩ := ihm (Nat.lt_succ_iff.mp hLt)
                obtain ⟨hPm, hEm⟩ := hQAll m (le_trans hk (Nat.lt_succ_iff.mp hLt))
                have hSm := r.step m
                generalize hActM : r.act m = aM at hSm
                generalize hS1 : r.state (m + 1) = s1 at hSm
                cases hSm with
                | sendBasic e _ hAct => exact absurd hAct (by simp [hPm (G.source e)])
                | recvBasic e _ _ hWire => rw [hEm e] at hWire; cases hWire
                | goPassive u hAct => exact absurd hAct (by simp [hPm u])
                | sendAck e _ => exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, e, Or.inl hActM⟩ hNo
                | recvAck e _ _ => exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, e, Or.inr hActM⟩ hNo
                | detect _ _ => exact ⟨hI, hO, hP, hW⟩
          -- Case 1: some edge `e` has `ackWire e ≠ []` at `k`.
          by_cases hExWire : ∃ e : Edge, (r.state k).ackWire e ≠ []
          · obtain ⟨e, hNE⟩ := hExWire
            have hAlwaysNE : ∀ j ≥ k, (r.state j).ackWire e ≠ [] := fun j hj => by
              rw [(hFrozen j hj).2.2.2]; exact hNE
            obtain ⟨j, hj, hActJ⟩ := r.fair_recvAck e k hAlwaysNE
            exact hNo ⟨j, hj, e, Or.inr hActJ⟩
          · -- Case 2: all `ackWire e = []` at `k`, so some edge has `inDeficit (G.target e) e > 0`.
            push Not at hExWire
            have hExIn : ∃ e : Edge, (r.state k).inDeficit (G.target e) e > 0 := by
              by_contra hAll0
              push Not at hAll0
              have hPot0 : dsPotential G (r.state k) = 0 := by
                unfold dsPotential
                apply Finset.sum_eq_zero; intro e _
                have h1 : (r.state k).inDeficit (G.target e) e = 0 := Nat.le_zero.mp (hAll0 e)
                rw [h1, hExWire e]; rfl
              omega
            -- Case 2a: some edge `e0` has `inDeficit (G.target e0) e0 > 0` and is NOT a last-parent ack!
            by_cases hNonLast : ∃ e0 : Edge, (r.state k).inDeficit (G.target e0) e0 > 0 ∧
                ¬ ((r.state k).parent (G.target e0) = some e0 ∧ (r.state k).inDeficit (G.target e0) e0 = 1)
            · obtain ⟨e0, hPos0, hNotLast⟩ := hNonLast
              have hAlwaysCan : ∀ j ≥ k, dsCanSendAck (r.state j) e0 := by
                intro j hj
                obtain ⟨hI, _, hP, _⟩ := hFrozen j hj
                exact ⟨by rw [hI]; exact hPos0, fun hLast => by rw [hP, hI] at hLast; exact absurd hLast hNotLast⟩
              obtain ⟨j, hj, hActJ⟩ := r.fair_sendAck e0 k hAlwaysCan
              exact hNo ⟨j, hj, e0, Or.inl hActJ⟩
            · -- Case 2b: every `e0` with `inDeficit (G.target e0) e0 > 0` has `parent (G.target e0) = some e0 ∧ inDeficit = 1`!
              push Not at hNonLast
              have hInvK := dsInv_reach (dsFairRun_reach r k)
              let Rrev : Node → Node → Prop := fun x y => DSParentRel G (r.state k) y x
              have hRevAcyc : ∀ u, ¬ Relation.TransGen Rrev u u := by
                have hFlip : ∀ a b, Relation.TransGen Rrev a b → Relation.TransGen (DSParentRel G (r.state k)) b a := by
                  intro a b h
                  induction h with
                  | single h1 => exact Relation.TransGen.single h1
                  | tail _ h1 ih => exact Relation.TransGen.head h1 ih
                exact fun u h => hInvK.parent_acyclic u (hFlip u u h)
              let S : Finset Node := Finset.univ.filter (fun u => ∃ e : Edge, (r.state k).inDeficit u e > 0)
              have hSNE : S.Nonempty := by
                obtain ⟨e, he⟩ := hExIn
                exact ⟨G.target e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he⟩⟩
              obtain ⟨u, huS, hLeaf⟩ := exists_parent_max hRevAcyc S hSNE
              obtain ⟨e0, hInU0⟩ := (Finset.mem_filter.mp huS).2
              have hTgtE0 : G.target e0 = u := by
                by_contra hNe
                have hZ := hInvK.in_local u e0 hNe; omega
              have hParE0 : (r.state k).parent u = some e0 ∧ (r.state k).inDeficit u e0 = 1 := by
                rw [← hTgtE0] at hInU0 ⊢; exact hNonLast e0 hInU0
              have hZeroOutU : ∀ e' : Edge, (r.state k).outDeficit u e' = 0 := by
                intro e'
                by_cases hSrc : G.source e' = u
                · have hBal := hInvK.edge_balance e'
                  rw [hSrc, (hQAll k hk).2 e', hExWire e'] at hBal
                  simp only [List.length_nil] at hBal
                  by_contra hPos
                  have hInTgtPos : (r.state k).inDeficit (G.target e') e' > 0 := by omega
                  have hParTgt := (hNonLast e' hInTgtPos).1
                  have hTgtInS : G.target e' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', hInTgtPos⟩
                  exact hLeaf (G.target e') hTgtInS ⟨e', hParTgt, hSrc⟩
                · exact hInvK.out_local u e' hSrc
              have hZeroOtherInU : ∀ e' : Edge, e' ≠ e0 → (r.state k).inDeficit u e' = 0 := by
                intro e' hNe
                by_contra hPos
                have hTgtE' : G.target e' = u := by
                  by_contra hNt; have hZ := hInvK.in_local u e' hNt; omega
                have hParE' := (hNonLast e' (by rw [hTgtE']; exact Nat.pos_of_ne_zero hPos)).1
                rw [hTgtE', hParE0.1] at hParE'
                cases hParE'; exact hNe rfl
              have hAlwaysCan : ∀ j ≥ k, dsCanSendAck (r.state j) e0 := by
                intro j hj
                obtain ⟨hI, hO, hP, _⟩ := hFrozen j hj
                obtain ⟨hPj, _⟩ := hQAll j (le_trans hk hj)
                refine ⟨by rw [hI, hTgtE0]; exact hInU0, fun _ => ?_⟩
                rw [hTgtE0, hO, hI]
                exact ⟨hPj u, hZeroOutU, hZeroOtherInU⟩
              obtain ⟨j, hj, hActJ⟩ := r.fair_sendAck e0 k hAlwaysCan
              exact hNo ⟨j, hj, e0, Or.inl hActJ⟩
        obtain ⟨j, hjGe, e, hActJ⟩ := hExAckStep
        obtain ⟨hPj, hEj⟩ := hQAll j (le_trans hk hjGe)
        have hStepJ := dsPotential_step_quiescent (r.step j) hPj hEj
        have hLt : dsPotential G (r.state (j + 1)) < p := by
          have hLe := hPotMono k j hk hjGe
          have hStrict := hStepJ.2 ⟨e, hActJ⟩
          omega
        obtain ⟨k1, hk1Ge, hZero⟩ := ih (dsPotential G (r.state (j + 1))) hLt (j + 1) (by omega) rfl
        exact ⟨k1, by omega, hZero⟩
  obtain ⟨k1, hk1Ge, hPot0⟩ := hReachZero (dsPotential G (r.state k0)) k0 le_rfl rfl
  -- From `k1` onwards, `dsPotential = 0`, hence `∀ e, outDeficit root e = 0` and `active root = false`!
  have hDetectEnabled : ∀ j ≥ k1, (r.state j).active root = false ∧ ∀ e, (r.state j).outDeficit root e = 0 := by
    intro j hj
    have hPotJ0 : dsPotential G (r.state j) = 0 :=
      Nat.le_zero.mp (hPot0 ▸ hPotMono k1 j hk1Ge hj)
    obtain ⟨hPj, hEj⟩ := hQAll j (le_trans hk1Ge hj)
    have hInvJ := dsInv_reach (dsFairRun_reach r j)
    refine ⟨hPj root, fun e => ?_⟩
    by_cases hSrc : G.source e = root
    · have hBal := hInvJ.edge_balance e
      have hTerm0 : 2 * (r.state j).inDeficit (G.target e) e + ((r.state j).ackWire e).length = 0 := by
        have hLe : 2 * (r.state j).inDeficit (G.target e) e + ((r.state j).ackWire e).length ≤ dsPotential G (r.state j) :=
          Finset.single_le_sum (f := fun x => 2 * (r.state j).inDeficit (G.target x) x + ((r.state j).ackWire x).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        omega
      have hOutEq : (r.state j).outDeficit root e = (r.state j).outDeficit (G.source e) e := by rw [hSrc]
      rw [hOutEq, hBal, hEj e]; simp only [List.length_nil]; omega
    · exact hInvJ.out_local root e hSrc
  obtain ⟨K, hKGe, hActK⟩ := r.fair_detect k1 hDetectEnabled
  have hStepK := r.step K
  generalize hS1 : r.state (K + 1) = s1 at hStepK
  rw [hActK] at hStepK
  cases hStepK with
  | detect _ _ => exact ⟨K + 1, by omega, by rw [hS1]⟩

end DijkstraScholten

/-! ## §2. Dijkstra–Feijen–van Gasteren (1983) / Safra (EWD998) Ring-Token Termination Detection -/

section SafraRing

/-- Global configuration of Safra's (EWD998) ring-token termination-detection
    algorithm over `n` processes (`Fin n`, `[NeZero n]`) with arbitrary asynchronous
    (even non-FIFO) basic-message delivery modeled by per-target in-flight message
    counts `wires : Fin n → Nat`. -/
structure SafraConfig (n : Nat) where
  active : Fin n → Bool
  black : Fin n → Bool
  msgCount : Fin n → Int
  wires : Fin n → Nat
  probeActive : Bool
  tokenPos : Fin n
  tokenBlack : Bool
  tokenCount : Int
  detected : Bool

/-- Initial configuration: arbitrary initial active set, all nodes white,
    all counters and wires zero, no probe active, token idle at node `0`. -/
def safraInit (n : Nat) [NeZero n] (initActive : Fin n → Bool) : SafraConfig n where
  active := initActive
  black _ := false
  msgCount _ := 0
  wires _ := 0
  probeActive := false
  tokenPos := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  tokenBlack := false
  tokenCount := 0
  detected := false

/-- Actions of Safra's (EWD998) ring-token termination detector. -/
inductive SafraAction (n : Nat) where
  | sendBasic (src dst : Fin n)
  | recvBasic (dst : Fin n)
  | goPassive (i : Fin n)
  | launchProbe
  | forwardToken (i : Fin n)
  | finishProbe

/-- Single-step transition relation of Safra's (EWD998) protocol.
    When `probeActive = false`, node `0` may launch a probe (placing a white
    token with `tokenCount = 0` at `n - 1` and whitening node `0`).
    When `probeActive = true` and `tokenPos = i` with `i.1 > 0` and `active i = false`,
    node `i` forwards the token to `i - 1`, accumulating `msgCount i` and OR-ing
    `black i` into `tokenBlack`, and whitening `black i := false`.
    When `probeActive = true` and `tokenPos = 0` and `active 0 = false`:
    if `black 0 = false ∧ tokenBlack = false ∧ tokenCount + msgCount 0 = 0`,
    node `0` sets `detected := true` (and `probeActive := false`); otherwise it
    resets `black 0 := false` and `probeActive := false` so a fresh probe can start. -/
inductive SafraStep (n : Nat) [NeZero n] :
    SafraConfig n → SafraAction n → SafraConfig n → Prop where
  | sendBasic (s : SafraConfig n) (src dst : Fin n)
      (hAct : s.active src = true) :
      SafraStep n s (.sendBasic src dst)
        { s with
          msgCount := Function.update s.msgCount src (s.msgCount src + 1)
          wires := Function.update s.wires dst (s.wires dst + 1) }
  | recvBasic (s : SafraConfig n) (dst : Fin n)
      (hWire : s.wires dst > 0) :
      SafraStep n s (.recvBasic dst)
        { s with
          active := Function.update s.active dst true
          black := Function.update s.black dst true
          msgCount := Function.update s.msgCount dst (s.msgCount dst - 1)
          wires := Function.update s.wires dst (s.wires dst - 1) }
  | goPassive (s : SafraConfig n) (i : Fin n)
      (hAct : s.active i = true) :
      SafraStep n s (.goPassive i)
        { s with active := Function.update s.active i false }
  | launchProbe (s : SafraConfig n)
      (hIdle : s.probeActive = false) :
      SafraStep n s .launchProbe
        { s with
          black := Function.update s.black ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ false
          probeActive := true
          tokenPos := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.zero_lt_one⟩
          tokenBlack := false
          tokenCount := 0 }
  | forwardToken (s : SafraConfig n) (i : Fin n)
      (hPr : s.probeActive = true)
      (hPos : s.tokenPos = i)
      (hPosGt : 0 < i.1)
      (hPass : s.active i = false) :
      SafraStep n s (.forwardToken i)
        { s with
          black := Function.update s.black i false
          tokenPos := ⟨i.1 - 1, by omega⟩
          tokenBlack := s.tokenBlack || s.black i
          tokenCount := s.tokenCount + s.msgCount i }
  | finishProbe (s : SafraConfig n)
      (hPr : s.probeActive = true)
      (hPos0 : s.tokenPos.1 = 0)
      (hPass0 : s.active ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = false) :
      SafraStep n s .finishProbe
        { s with
          black := Function.update s.black ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ false
          probeActive := false
          detected :=
            s.detected ||
            (!s.black ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ &&
             !s.tokenBlack &&
             decide (s.tokenCount + s.msgCount ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 0)) }

/-- Reachability from `safraInit n initActive`. -/
def SafraReach (n : Nat) [NeZero n] (initActive : Fin n → Bool) (s : SafraConfig n) : Prop :=
  Relation.ReflTransGen (fun s1 s2 => ∃ a, SafraStep n s1 a s2) (safraInit n initActive) s

/-- The classic Dijkstra–Feijen–van Gasteren / Safra (EWD998) three-way
    probe invariant `P0 ∨ P1 ∨ P2`:
    - `P0`: every node `j > tokenPos` is passive and `tokenCount = ∑_{j > tokenPos} msgCount j`,
    - `P1`: `tokenCount + ∑_{j ≤ tokenPos} msgCount j > 0`,
    - `P2`: `tokenBlack = true ∨ ∃ j ≤ tokenPos, black j = true`. -/
def SafraEWD998 {n : Nat} (s : SafraConfig n) : Prop :=
  s.probeActive = true →
    ((∀ j : Fin n, s.tokenPos.1 < j.1 → s.active j = false) ∧
      s.tokenCount = ∑ j ∈ Finset.univ.filter (fun j : Fin n => s.tokenPos.1 < j.1), s.msgCount j) ∨
    (s.tokenCount + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ s.tokenPos.1), s.msgCount j > 0) ∨
    (s.tokenBlack = true ∨ ∃ j : Fin n, j.1 ≤ s.tokenPos.1 ∧ s.black j = true)

/-- Combined inductive invariant for Safra's (EWD998) ring-token algorithm. -/
structure SafraInv {n : Nat} (s : SafraConfig n) : Prop where
  count_balance : ∑ i : Fin n, s.msgCount i = ∑ i : Fin n, (s.wires i : Int)
  ewd998 : SafraEWD998 s
  detect_sound : s.detected = true → (∀ i : Fin n, s.active i = false) ∧ (∀ i : Fin n, s.wires i = 0)

private lemma safra_sum_split {n : Nat} (t : Nat) (f : Fin n → Int) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 ≤ t), f j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => t < j.1), f j) =
    ∑ j : Fin n, f j := by
  have hDisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.1 ≤ t))
      (Finset.univ.filter (fun j : Fin n => t < j.1)) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
  rw [← Finset.sum_union hDisj]
  congr 1; ext j
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact le_or_gt j.1 t

private lemma safra_sum_update_add {n : Nat} (f : Fin n → Int) (i : Fin n) (δ : Int) :
    ∑ j : Fin n, Function.update f i (f i + δ) j = (∑ j : Fin n, f j) + δ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, Function.update f i (f i + δ) x =
      ∑ x ∈ Finset.univ.erase i, f x := by
    apply Finset.sum_congr rfl; intro x hx
    exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
  rw [hRest, Function.update_self]; ring

private lemma safra_sum_nat_update_add {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    ∑ j : Fin n, (Function.update f i (f i + 1) j : Int) = (∑ j : Fin n, (f j : Int)) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, (Function.update f i (f i + 1) x : Int) =
      ∑ x ∈ Finset.univ.erase i, (f x : Int) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self]; push_cast; ring

private lemma safra_sum_nat_update_sub {n : Nat} (f : Fin n → Nat) (i : Fin n) (hPos : f i > 0) :
    ∑ j : Fin n, (Function.update f i (f i - 1) j : Int) = (∑ j : Fin n, (f j : Int)) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hRest : ∑ x ∈ Finset.univ.erase i, (Function.update f i (f i - 1) x : Int) =
      ∑ x ∈ Finset.univ.erase i, (f x : Int) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  rw [hRest, Function.update_self]
  have hSub : ((f i - 1 : Nat) : Int) = (f i : Int) - 1 := Int.ofNat_sub hPos
  rw [hSub]; ring

private lemma safra_filter_update_mem {n : Nat} (S : Finset (Fin n)) (f : Fin n → Int)
    (i : Fin n) (hi : i ∈ S) (δ : Int) :
    ∑ j ∈ S, Function.update f i (f i + δ) j = (∑ j ∈ S, f j) + δ := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
  have hRest : ∑ x ∈ S.erase i, Function.update f i (f i + δ) x = ∑ x ∈ S.erase i, f x := by
    apply Finset.sum_congr rfl; intro x hx
    exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
  rw [hRest, Function.update_self]; ring

private lemma safra_filter_update_not_mem {n : Nat} (S : Finset (Fin n)) (f : Fin n → Int)
    (i : Fin n) (hi : i ∉ S) (v : Int) :
    ∑ j ∈ S, Function.update f i v j = ∑ j ∈ S, f j := by
  apply Finset.sum_congr rfl; intro x hx
  have hne : x ≠ i := fun hEq => hi (hEq ▸ hx)
  exact Function.update_of_ne hne _ _

private lemma safraInv_init (n : Nat) [NeZero n] (initActive : Fin n → Bool) :
    SafraInv (safraInit n initActive) where
  count_balance := by simp [safraInit]
  ewd998 h := by simp [safraInit] at h
  detect_sound h := by simp [safraInit] at h

private lemma safraInv_step {n : Nat} [NeZero n] {s s' : SafraConfig n} {a : SafraAction n}
    (hInv : SafraInv s) (hStep : SafraStep n s a s') :
    SafraInv s' := by
  cases hStep with
  | sendBasic src dst hAct =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [safra_sum_update_add, safra_sum_nat_update_add, hInv.count_balance]
    · intro hPr
      dsimp only
      rcases hInv.ewd998 hPr with ⟨hPassGt, hTC⟩ | hP1 | hP2
      · by_cases hLe : src.1 ≤ s.tokenPos.1
        · left
          refine ⟨hPassGt, ?_⟩
          rw [safra_filter_update_not_mem _ _ src (by simp; omega), hTC]
        · exact absurd hAct (by simp [hPassGt src (by omega)])
      · right; left
        by_cases hLe : src.1 ≤ s.tokenPos.1
        · rw [safra_filter_update_mem _ _ src (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hLe)]; omega
        · rw [safra_filter_update_not_mem _ _ src (by simp; omega)]; exact hP1
      · right; right; exact hP2
    · intro hDet
      obtain ⟨hAllP, _⟩ := hInv.detect_sound hDet
      exact absurd hAct (by simp [hAllP src])
  | recvBasic dst hWire =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      have hSub : s.msgCount dst - 1 = s.msgCount dst + (-1) := by ring
      rw [hSub, safra_sum_update_add, safra_sum_nat_update_sub _ _ hWire, hInv.count_balance]; ring
    · intro hPr
      dsimp only
      by_cases hLe : dst.1 ≤ s.tokenPos.1
      · right; right; right
        exact ⟨dst, hLe, by simp [Function.update]⟩
      · have hGt : s.tokenPos.1 < dst.1 := by omega
        rcases hInv.ewd998 hPr with ⟨_, hTC⟩ | hP1 | hP2
        · -- `P0` held before receiving, and `wires dst > 0` implies `∑ msgCount ≥ 1`, so `P1` ALREADY held!
          right; left
          have hNonneg : ∀ j : Fin n, (0 : Int) ≤ (s.wires j : Int) := fun _ => Int.natCast_nonneg _
          have hSumPos : ∑ j : Fin n, (s.wires j : Int) > 0 := by
            have h1 := Finset.single_le_sum (fun j _ => hNonneg j) (Finset.mem_univ dst)
            omega
          have hSplit := safra_sum_split s.tokenPos.1 s.msgCount
          rw [safra_filter_update_not_mem _ _ dst (by simp; omega)]
          have hTot := hInv.count_balance
          omega
        · right; left
          rw [safra_filter_update_not_mem _ _ dst (by simp; omega)]; exact hP1
        · right; right
          rcases hP2 with hTB | ⟨j, hjLe, hjB⟩
          · exact Or.inl hTB
          · right
            refine ⟨j, hjLe, ?_⟩
            have hne : j ≠ dst := fun hEq => by omega
            rw [Function.update_of_ne hne]; exact hjB
    · intro hDet
      obtain ⟨_, hEmpty⟩ := hInv.detect_sound hDet
      have := hEmpty dst; omega
  | goPassive i _ =>
    refine ⟨hInv.count_balance, ?_, ?_⟩
    · intro hPr
      dsimp only
      rcases hInv.ewd998 hPr with ⟨hPassGt, hTC⟩ | hP1 | hP2
      · left
        refine ⟨fun j hj => ?_, hTC⟩
        by_cases hji : j = i
        · subst hji; simp [Function.update]
        · rw [Function.update_of_ne hji]; exact hPassGt j hj
      · right; left; exact hP1
      · right; right; exact hP2
    · intro hDet
      obtain ⟨hAllP, hEmpty⟩ := hInv.detect_sound hDet
      refine ⟨fun j => ?_, hEmpty⟩
      dsimp only
      by_cases hji : j = i
      · subst hji; simp [Function.update]
      · rw [Function.update_of_ne hji]; exact hAllP j
  | launchProbe _ =>
    refine ⟨hInv.count_balance, ?_, hInv.detect_sound⟩
    intro _
    left
    dsimp only
    have hEmpty : Finset.univ.filter (fun j : Fin n => n - 1 < j.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    refine ⟨fun j hj => by omega, ?_⟩
    rw [hEmpty, Finset.sum_empty]
  | forwardToken i hPr hPos hPosGt hPass =>
    refine ⟨hInv.count_balance, ?_, hInv.detect_sound⟩
    intro _
    dsimp only
    rcases hInv.ewd998 hPr with ⟨hPassGt, hTC⟩ | hP1 | hP2
    · left
      refine ⟨fun j hj => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; exact hPass
        · have hjGt : s.tokenPos.1 < j.1 := by rw [hPos]; omega
          exact hPassGt j hjGt
      · have hSetEq : Finset.univ.filter (fun j : Fin n => i.1 - 1 < j.1) =
            insert i (Finset.univ.filter (fun j : Fin n => s.tokenPos.1 < j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hPos]
          constructor
          · intro hj
            by_cases hEq : j.1 = i.1
            · left; exact Fin.ext hEq
            · right; omega
          · rintro (rfl | hj) <;> omega
        have hNotMem : i ∉ Finset.univ.filter (fun j : Fin n => s.tokenPos.1 < j.1) := by
          simp [hPos]
        rw [hSetEq, Finset.sum_insert hNotMem, hTC]; ring
    · right; left
      have hSetEq : Finset.univ.filter (fun j : Fin n => j.1 ≤ s.tokenPos.1) =
          insert i (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1 - 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hPos]
        constructor
        · intro hj
          by_cases hEq : j.1 = i.1
          · left; exact Fin.ext hEq
          · right; omega
        · rintro (rfl | hj) <;> omega
      have hNotMem : i ∉ Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hSetEq, Finset.sum_insert hNotMem] at hP1
      omega
    · right; right
      rcases hP2 with hTB | ⟨j, hjLe, hjB⟩
      · left; simp [hTB]
      · by_cases hji : j = i
        · subst hji; left; simp [hjB]
        · right
          refine ⟨j, ?_, ?_⟩
          · rw [hPos] at hjLe
            have : j.1 ≠ i.1 := fun hEq => hji (Fin.ext hEq)
            omega
          · rw [Function.update_of_ne hji]; exact hjB
  | finishProbe hPr hPos0 hPass0 =>
    refine ⟨hInv.count_balance, fun h => by simp at h, ?_⟩
    intro hDet
    dsimp only at hDet
    rw [Bool.or_eq_true] at hDet
    rcases hDet with hOld | hNew
    · exact hInv.detect_sound hOld
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hNew
      obtain ⟨⟨hWhite0, hTBFalse⟩, hCntZero⟩ := hNew
      let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      have hFilter0 : Finset.univ.filter (fun j : Fin n => j.1 ≤ s.tokenPos.1) = {z0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hPos0]
        constructor
        · intro hj; exact Fin.ext (Nat.le_zero.mp hj)
        · rintro rfl; exact le_rfl
      rcases hInv.ewd998 hPr with ⟨hPassGt, hTC⟩ | hP1 | hP2
      · -- `P0` holds at `tokenPos = 0`!
        have hAllPass : ∀ j : Fin n, s.active j = false := by
          intro j
          by_cases hj0 : j = z0
          · subst hj0; exact hPass0
          · have hGt : s.tokenPos.1 < j.1 := by
              rw [hPos0]
              have : j.1 ≠ 0 := fun hEq => hj0 (Fin.ext hEq)
              omega
            exact hPassGt j hGt
        have hSplit := safra_sum_split s.tokenPos.1 s.msgCount
        rw [hFilter0, Finset.sum_singleton, ← hTC] at hSplit
        have hSumWires0 : ∑ j : Fin n, (s.wires j : Int) = 0 := by
          rw [← hInv.count_balance, ← hSplit]; dsimp only [z0] at *; omega
        have hAllWires0 : ∀ j : Fin n, s.wires j = 0 := by
          intro j
          by_contra hPos
          have hNonneg : ∀ x : Fin n, (0 : Int) ≤ (s.wires x : Int) := fun _ => Int.natCast_nonneg _
          have h1 := Finset.single_le_sum (fun x _ => hNonneg x) (Finset.mem_univ j)
          omega
        exact ⟨hAllPass, hAllWires0⟩
      · rw [hFilter0, Finset.sum_singleton] at hP1
        dsimp only [z0] at hP1
        exact absurd hP1 (by omega)
      · rcases hP2 with hTB | ⟨j, hjLe, hjB⟩
        · exact absurd hTB (by simp [hTBFalse])
        · have hjEq : j = z0 := Fin.ext (by dsimp only [z0]; rw [hPos0] at hjLe; omega)
          subst hjEq; dsimp only [z0] at hjB; exact absurd hjB (by rw [hWhite0]; decide)

private lemma safraInv_reach {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) : SafraInv s := by
  induction hReach with
  | refl => exact safraInv_init n initActive
  | tail _ hStep ih =>
    obtain ⟨_, hS⟩ := hStep
    exact safraInv_step ih hS

/-- **Safra (EWD998) Count Conservation**:
    In every reachable configuration, the sum of all per-node message counters
    equals the total number of basic messages currently in flight. -/
theorem safra_count_conservation {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) :
    ∑ i : Fin n, s.msgCount i = ∑ i : Fin n, (s.wires i : Int) :=
  (safraInv_reach hReach).count_balance

/-- **Safra (EWD998) Ring-Token Invariant**:
    In every reachable configuration with an active probe, the three-way
    Dijkstra–Feijen–van Gasteren / Safra disjunction `P0 ∨ P1 ∨ P2` holds. -/
theorem safra_ewd998_invariant {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) :
    SafraEWD998 s :=
  (safraInv_reach hReach).ewd998

/-- **Safra (EWD998) Termination Safety**:
    Whenever node `0` sets `detected = true` in a reachable configuration,
    every node is passive and zero basic messages are in flight. -/
theorem safra_termination_safety {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) (hDet : s.detected = true) :
    (∀ i : Fin n, s.active i = false) ∧ (∀ i : Fin n, s.wires i = 0) :=
  (safraInv_reach hReach).detect_sound hDet

/-- Infinite weakly fair execution of Safra's (EWD998) ring-token algorithm. -/
structure SafraFairRun (n : Nat) [NeZero n] (initActive : Fin n → Bool) where
  state : Nat → SafraConfig n
  act : Nat → SafraAction n
  init : state 0 = safraInit n initActive
  step : ∀ k, SafraStep n (state k) (act k) (state (k + 1))
  fair_launch : ∀ k, (∀ j ≥ k, (state j).probeActive = false) → ∃ j ≥ k, act j = .launchProbe
  fair_forward : ∀ (i : Fin n) (k : Nat),
    (∀ j ≥ k, (state j).probeActive = true ∧ (state j).tokenPos = i ∧ 0 < i.1 ∧ (state j).active i = false) →
    ∃ j ≥ k, act j = .forwardToken i
  fair_finish : ∀ k,
    (∀ j ≥ k, (state j).probeActive = true ∧ (state j).tokenPos.1 = 0 ∧
      (state j).active ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = false) →
    ∃ j ≥ k, act j = .finishProbe

private lemma safraFairRun_reach {n : Nat} [NeZero n] {initActive : Fin n → Bool}
    (r : SafraFairRun n initActive) (k : Nat) :
    SafraReach n initActive (r.state k) := by
  induction k with
  | zero => rw [r.init]; exact Relation.ReflTransGen.refl
  | succ m ih => exact Relation.ReflTransGen.tail ih ⟨r.act m, r.step m⟩

private lemma safra_quiescent_stable {n : Nat} [NeZero n] {s s' : SafraConfig n} {a : SafraAction n}
    (hStep : SafraStep n s a s')
    (hPass : ∀ i, s.active i = false) (hEmpty : ∀ i, s.wires i = 0) :
    (∀ i, s'.active i = false) ∧ (∀ i, s'.wires i = 0) := by
  cases hStep with
  | sendBasic src _ hAct => exact absurd hAct (by simp [hPass src])
  | recvBasic dst hWire => have := hEmpty dst; omega
  | goPassive i hAct => exact absurd hAct (by simp [hPass i])
  | launchProbe _ => exact ⟨hPass, hEmpty⟩
  | forwardToken _ _ _ _ _ => exact ⟨hPass, hEmpty⟩
  | finishProbe _ _ _ => exact ⟨hPass, hEmpty⟩

/-- **Safra (EWD998) Termination Liveness**:
    In any weakly fair run `r`, once the underlying computation becomes globally
    quiescent at step `k0`, node `0` eventually sets `detected = true`
    (completing any in-progress tainted probe, whitening all nodes on Pass 1,
    and detecting termination on Pass 2). -/
theorem safra_termination_liveness {n : Nat} [NeZero n] {initActive : Fin n → Bool}
    (r : SafraFairRun n initActive) (k0 : Nat)
    (hPass0 : ∀ i, (r.state k0).active i = false)
    (hEmpty0 : ∀ i, (r.state k0).wires i = 0) :
    ∃ K ≥ k0, (r.state K).detected = true := by
  have hQAll : ∀ j ≥ k0, (∀ i, (r.state j).active i = false) ∧ (∀ i, (r.state j).wires i = 0) := by
    intro j hj
    induction j with
    | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hPass0, hEmpty0⟩
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hLt
      · exact ⟨hPass0, hEmpty0⟩
      · obtain ⟨hP, hE⟩ := ih (Nat.lt_succ_iff.mp hLt)
        exact safra_quiescent_stable (r.step m) hP hE
  -- In a quiescent state, `probeActive = false` forces `launchProbe` at the very next step.
  have hStepIdle : ∀ k ≥ k0, (r.state k).probeActive = false →
      (r.state (k + 1)).probeActive = true ∧
      (r.state (k + 1)).tokenPos.1 = n - 1 ∧
      (r.state (k + 1)).tokenBlack = false ∧
      (r.state (k + 1)).tokenCount = 0 ∧
      (∀ u : Fin n, (r.state k).black u = false → (r.state (k + 1)).black u = false) := by
    intro k hk hIdle
    obtain ⟨hPk, hEk⟩ := hQAll k hk
    have hSk := r.step k
    generalize hActK : r.act k = aK at hSk
    generalize hS1 : r.state (k + 1) = s1 at hSk
    cases hSk with
    | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
    | recvBasic dst hW => have := hEk dst; omega
    | goPassive i hAct => exact absurd hAct (by simp [hPk i])
    | launchProbe _ =>
      refine ⟨rfl, rfl, rfl, rfl, fun u hu => ?_⟩
      dsimp only
      by_cases hu0 : u = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      · subst hu0; simp [Function.update]
      · rw [Function.update_of_ne hu0]; exact hu
    | forwardToken _ hPr _ _ _ => simp [hIdle] at hPr
    | finishProbe hPr _ _ => simp [hIdle] at hPr
  -- In a quiescent state, `probeActive = true` with `tokenPos.1 = t` finishes in `t + 1` steps,
  -- whitening all nodes `≤ t`, and if all nodes start white with `tokenBlack = false` and
  -- `tokenCount = ∑_{u > t} msgCount u`, sets `detected = true`!
  have hSweep : ∀ t : Nat, ∀ k ≥ k0,
      (r.state k).probeActive = true → (r.state k).tokenPos.1 = t →
      (∀ u : Fin n, t < u.1 → (r.state k).black u = false) →
      (r.state k).tokenCount = ∑ u ∈ Finset.univ.filter (fun u : Fin n => t < u.1), (r.state k).msgCount u →
      (r.state (k + t + 1)).probeActive = false ∧
      (∀ u : Fin n, (r.state (k + t + 1)).black u = false) ∧
      ((r.state k).tokenBlack = false → (∀ u : Fin n, (r.state k).black u = false) →
        (r.state (k + t + 1)).detected = true) := by
    intro t
    induction t with
    | zero =>
      intro k hk hPr hPos0 hWhiteGt hTC
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | forwardToken _ _ hPos hGt _ => rw [hPos] at hPos0; omega
      | finishProbe _ _ _ =>
        refine ⟨rfl, ?_, ?_⟩
        · intro u; dsimp only
          by_cases hu0 : u = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
          · subst hu0; simp [Function.update]
          · rw [Function.update_of_ne hu0]
            have hGt : 0 < u.1 := by
              have : u.1 ≠ 0 := fun hEq => hu0 (Fin.ext hEq); omega
            exact hWhiteGt u hGt
        · intro hTB hAllW
          have hInvK := safraInv_reach (safraFairRun_reach r k)
          have hSum0 : ∑ u : Fin n, (r.state k).msgCount u = 0 := by
            rw [hInvK.count_balance]
            apply Finset.sum_eq_zero; intro u _
            simp [hEk u]
          have hSplit := safra_sum_split 0 (r.state k).msgCount
          have hF0 : Finset.univ.filter (fun u : Fin n => u.1 ≤ 0) =
              {⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hu; exact Fin.ext (Nat.le_zero.mp hu)
            · rintro rfl; exact le_rfl
          rw [hF0, Finset.sum_singleton, ← hTC, hSum0] at hSplit
          have hZero : (r.state k).tokenCount + (r.state k).msgCount ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 0 := by omega
          dsimp only; simp [hTB, hAllW _]; right; exact decide_eq_true hZero
    | succ t' ih =>
      intro k hk hPr hPosS hWhiteGt hTC
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | finishProbe _ hP0 _ => omega
      | forwardToken i _ hPos hGt _ =>
        have hiVal : i.1 = t' + 1 := by rw [← hPos]; exact hPosS
        have hPr1 : (r.state (k + 1)).probeActive = true := by rw [hS1]; exact hPr
        have hPos1 : (r.state (k + 1)).tokenPos.1 = t' := by rw [hS1]; dsimp; omega
        have hWhite1 : ∀ u : Fin n, t' < u.1 → (r.state (k + 1)).black u = false := by
          intro u hu; rw [hS1]; dsimp only
          by_cases hui : u = i
          · subst hui; simp [Function.update]
          · rw [Function.update_of_ne hui]
            have : u.1 ≠ i.1 := fun hEq => hui (Fin.ext hEq)
            exact hWhiteGt u (by omega)
        have hTC1 : (r.state (k + 1)).tokenCount =
            ∑ u ∈ Finset.univ.filter (fun u : Fin n => t' < u.1), (r.state (k + 1)).msgCount u := by
          rw [hS1]; dsimp only
          have hSetEq : Finset.univ.filter (fun u : Fin n => t' < u.1) =
              insert i (Finset.univ.filter (fun u : Fin n => t' + 1 < u.1)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hu
              by_cases hEq : u.1 = i.1
              · left; exact Fin.ext hEq
              · right; omega
            · rintro (rfl | hu) <;> omega
          have hNotMem : i ∉ Finset.univ.filter (fun u : Fin n => t' + 1 < u.1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hSetEq, Finset.sum_insert hNotMem, hTC]; ring
        have hIdxEq : k + (t' + 1) + 1 = (k + 1) + t' + 1 := by omega
        rw [hIdxEq]
        obtain ⟨hId, hAllW, hDet⟩ := ih (k + 1) (by omega) hPr1 hPos1 hWhite1 hTC1
        refine ⟨hId, hAllW, fun hTB hW0 => ?_⟩
        apply hDet
        · rw [hS1]; dsimp only; simp [hTB, hW0 i]
        · intro u; rw [hS1]; dsimp only
          by_cases hui : u = i
          · subst hui; simp [Function.update]
          · rw [Function.update_of_ne hui]; exact hW0 u
  -- Also finish any arbitrary active probe at `k0` (without needing `hWhiteGt`/`hTC`):
  have hFinishAny : ∀ t : Nat, ∀ k ≥ k0,
      (r.state k).probeActive = true → (r.state k).tokenPos.1 = t →
      (r.state (k + t + 1)).probeActive = false := by
    intro t
    induction t with
    | zero =>
      intro k hk hPr hPos0
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | forwardToken _ _ hPos hGt _ => rw [hPos] at hPos0; omega
      | finishProbe _ _ _ => rfl
    | succ t' ih =>
      intro k hk hPr hPosS
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | finishProbe _ hP0 _ => omega
      | forwardToken i _ hPos hGt _ =>
        have hiVal : i.1 = t' + 1 := by rw [← hPos]; exact hPosS
        rw [show k + (t' + 1) + 1 = (k + 1) + t' + 1 by omega]
        exact ih (k + 1) (by omega) (by rw [hS1]; exact hPr) (by rw [hS1]; dsimp; omega)
  -- Step 1: Reach `kIdle ≥ k0` with `probeActive = false`.
  have hReachIdle : ∃ kIdle ≥ k0, (r.state kIdle).probeActive = false := by
    cases hPr0 : (r.state k0).probeActive with
    | false => exact ⟨k0, le_rfl, hPr0⟩
    | true => exact ⟨k0 + (r.state k0).tokenPos.1 + 1, by omega, hFinishAny _ k0 le_rfl hPr0 rfl⟩
  obtain ⟨kIdle, hkIdleGe, hIdle⟩ := hReachIdle
  -- Pass 1: Launch and sweep to whiten EVERY node!
  obtain ⟨hPr1, hPos1, _, hTC1, _⟩ := hStepIdle kIdle hkIdleGe hIdle
  have hEmptyGt : Finset.univ.filter (fun u : Fin n => n - 1 < u.1) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
  obtain ⟨hIdleW, hAllWhiteW, _⟩ :=
    hSweep (n - 1) (kIdle + 1) (by omega) hPr1 hPos1 (fun u hu => by omega)
      (by rw [hEmptyGt, Finset.sum_empty]; exact hTC1)
  -- Pass 2: Launch a fresh probe with ALL nodes white → guaranteed detection!
  let kW := kIdle + 1 + (n - 1) + 1
  obtain ⟨hPr2, hPos2, hTB2, hTC2, hWhitePres2⟩ := hStepIdle kW (by omega) hIdleW
  have hAllWhiteL2 : ∀ u : Fin n, (r.state (kW + 1)).black u = false :=
    fun u => hWhitePres2 u (hAllWhiteW u)
  obtain ⟨_, _, hDet2⟩ :=
    hSweep (n - 1) (kW + 1) (by omega) hPr2 hPos2 (fun u hu => by omega)
      (by rw [hEmptyGt, Finset.sum_empty]; exact hTC2)
  exact ⟨kW + 1 + (n - 1) + 1, by omega, hDet2 hTB2 hAllWhiteL2⟩

end SafraRing

end DistributedAlgorithms.GlobalSnapshots.TerminationDetection
