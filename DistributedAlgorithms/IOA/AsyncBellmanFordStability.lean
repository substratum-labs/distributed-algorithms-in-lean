import DistributedAlgorithms.IOA.AsyncBellmanFordSimple
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable [Fintype Node] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private noncomputable def below (costs : Finset ℝ≥0) : Option ℝ≥0 → Finset ℝ≥0
  | none => costs
  | some distance => by
    classical
    exact costs.filter (· < distance)

private theorem below_ssubset (costs : Finset ℝ≥0) {old new : Option ℝ≥0}
    (changed : new ≠ old)
    (decreases : ∀ m, old = some m → ∃ n ≤ m, new = some n)
    (memCosts : ∀ m, new = some m → m ∈ costs) :
    below costs new ⊂ below costs old := by
  classical
  cases old with
  | none =>
    cases new with
    | none => exact (changed rfl).elim
    | some n =>
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro eq
      have included : n ∈ below costs (some n) := eq.symm ▸ memCosts n rfl
      exact (lt_irrefl n) ((Finset.mem_filter.mp included).2)
  | some m =>
    obtain ⟨n,small,rfl⟩ := decreases m rfl
    have strict : n < m := lt_of_le_of_ne small (fun eq => changed (congrArg some eq))
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro cost mem
      have h := Finset.mem_filter.mp (show cost ∈ costs.filter (· < n) from mem)
      exact Finset.mem_filter.mpr ⟨h.1,h.2.trans_le small⟩
    · intro eq
      have mem : n ∈ below costs (some m) := Finset.mem_filter.mpr ⟨memCosts n rfl,strict⟩
      have included : n ∈ below costs (some n) := eq.symm ▸ mem
      exact (lt_irrefl n) ((Finset.mem_filter.mp included).2)

/-- With finitely many nodes and edges, each execution reaches a boundary
after which no local distance ever changes. This holds without fairness;
a separate argument must show that the stable values are optimal. -/
theorem eventually_stable_distances (run : r.IsExecution (network G root w)) :
    ∃ k, ∀ j ≥ k, ∀ i, (node (r.stateAt j) i).distance = (node (r.stateAt k) i).distance := by
  classical
  obtain ⟨costs,mem⟩ := finite_candidate_values G w
  let rank (i : Node) (k : ℕ) := (below costs (node (r.stateAt k) i).distance).card
  have minimum (i : Node) : ∃ n, ∃ j, rank i j = n := ⟨rank i 0,0,rfl⟩
  choose atMin attained using fun i => Nat.find_spec (minimum i)
  have stays (i : Node) (j : ℕ) (later : atMin i ≤ j) :
      (node (r.stateAt j) i).distance = (node (r.stateAt (atMin i)) i).distance := by
    by_contra change
    have strict := Finset.card_lt_card (below_ssubset costs change
      (fun _ => distance_persists run later) (fun m => mem run j i m))
    change rank i j < rank i (atMin i) at strict
    rw [attained i] at strict
    exact (not_lt_of_ge (Nat.find_min' (minimum i) ⟨j,rfl⟩)) strict
  let k := (Finset.univ : Finset Node).sup atMin
  refine ⟨k,?_⟩
  intro j later i
  have bound : atMin i ≤ k := Finset.le_sup (f := atMin) (Finset.mem_univ i)
  exact (stays i j (bound.trans later)).trans (stays i k bound).symm

end DistributedAlgorithms.AsyncBellmanFord

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def sentOn (e : Edge) (a : Act Node Edge) : Nat :=
  match a with
  | .send d _ => if d = e then 1 else 0
  | _ => 0

private noncomputable def portCredit (costs : Finset ℝ≥0) (s : Local Edge) (e : Edge) : Nat :=
  (below costs s.distance).card + (s.pending e).length

private theorem port_credit_step (costs : Finset ℝ≥0) {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t)
    (covered : ∀ i m, (node t i).distance = some m → m ∈ costs) (e : Edge) :
    portCredit costs (node t (G.source e)) e + sentOn e a ≤ portCredit costs (node s (G.source e)) e := by
  by_cases same : owner G a = G.source e
  · rw [← same]
    have localMove := owner_step move
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop i =>
      rw [localMove.2]
      simp [portCredit,sentOn]
    | send d m =>
      obtain ⟨_,_,tail,queued,post⟩ := localMove
      rw [post]
      by_cases samePort : d = e
      · subst d
        simp only [portCredit,sentOn,Function.update_self,queued,List.length_cons,Nat.add_assoc]
        exact le_rfl
      · simp [portCredit,sentOn,samePort,Function.update_of_ne (Ne.symm samePort)]
    | receive d m =>
      have post := localMove.2
      simp only [relax] at post
      split at post
      · rename_i update
        have installed : (node t (G.target d)).distance = some (m+w.cost d) := by
          simp only [owner] at post
          rw [post]
        have smaller : (below costs (some (m+w.cost d))).card <
            (below costs (node s (G.target d)).distance).card := by
          apply Finset.card_lt_card
          refine below_ssubset costs ?_ (fun b prior => ?_) (fun b equal => ?_)
          · intro eq
            have lt := update.2
            change improves (m+w.cost d) (node s (G.target d)).distance at lt
            rw [← eq] at lt
            exact (lt_irrefl (m+w.cost d)) lt
          · have lt := update.2
            change improves (m+w.cost d) (node s (G.target d)).distance at lt
            rw [prior] at lt
            exact ⟨m+w.cost d,(show m+w.cost d < b from lt).le,rfl⟩
          · exact covered _ _ (installed.trans equal)
        simp only [owner] at post
        simp only [sentOn,Nat.add_zero,portCredit,owner,post]
        change (below costs (some (m+w.cost d))).card +
          (if G.source e = G.target d ∧ e ≠ G.reverse d then
            (node s (G.target d)).pending e ++ [m+w.cost d]
          else (node s (G.target d)).pending e).length ≤
          (below costs (node s (G.target d)).distance).card + ((node s (G.target d)).pending e).length
        by_cases adds : G.source e = G.target d ∧ e ≠ G.reverse d
        · rw [ite_eq_left adds,List.length_append,List.length_singleton]
          omega
        · rw [ite_eq_right adds]
          omega
      · rw [post]
        simp [sentOn]
  · rw [other_node move same]
    have none : sentOn e a = 0 := by
      cases a <;> simp [sentOn]
      rename_i d m
      intro eq
      subst d
      exact same rfl
    rw [none,Nat.add_zero]

variable [Fintype Edge]

private noncomputable def work (G : Wiring Node Edge) (costs : Finset ℝ≥0)
    (s : Config Node Edge) : Nat :=
  ∑ e, portCredit costs (node s (G.source e)) e

private def charge (a : Act Node Edge) : Nat :=
  match a with
  | .send _ _ => 1
  | _ => 0

omit [DecidableEq Node] in
private theorem sum_sentOn (a : Act Node Edge) :
    (∑ e : Edge, sentOn e a) = charge a := by
  cases a <;> simp [sentOn,charge]
  rename_i d m
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ different
    simp [Ne.symm different]
  · simp

private theorem budget_step (costs : Finset ℝ≥0) {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t)
    (covered : ∀ i m, (node t i).distance = some m → m ∈ costs) :
    work G costs t + (∑ e : Edge, sentOn e a) ≤ work G costs s := by
  unfold work
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => port_credit_step costs move covered e)


/-- Count actual sends on one directed port through the chosen boundary. -/
def sendCountOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  r.events.count (fun event => match event.1 with
    | .send d _ => if d = e then some () else none
    | _ => none)

omit [Fintype Edge] in
private theorem initial_port_credit_le (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (covered : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs) (e : Edge) :
    portCredit costs (node (r.stateAt 0) (G.source e)) e ≤ costs.card := by
  have init : node (r.stateAt 0) (G.source e) = initial G root (G.source e) := run.1 (.inl (G.source e))
  rw [init]
  by_cases atRoot : G.source e = root
  · have hasZero := covered 0 (G.source e) 0 (by rw [init]; simp only [initial,atRoot,ite_true])
    have positive := Finset.card_pos.mpr ⟨0,hasZero⟩
    have noNegative : costs.filter (· < (0 : ℝ≥0)) = ∅ := by
      ext d
      simp [not_lt_zero]
    simpa [portCredit,initial,atRoot,below,noNegative] using positive
  · simp only [portCredit,initial,atRoot,ite_false,false_and,List.length_nil,Nat.add_zero,below,le_refl]

omit [Fintype Edge] in
/-- On each port, the actual sends and the local pending queue share a
single candidate budget, without a fairness assumption. -/
theorem sendCountOn_add_pending_le (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (covered : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs) (e : Edge) (k : Nat) :
    sendCountOn r e k + ((node (r.stateAt k) (G.source e)).pending e).length ≤ costs.card := by
  have balance : sendCountOn r e k + portCredit costs (node (r.stateAt k) (G.source e)) e ≤
      portCredit costs (node (r.stateAt 0) (G.source e)) e := by
    induction k with
    | zero => simp [sendCountOn]
    | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,sendCountOn,Word.count_succ,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have step := port_credit_step costs (run.2 _ _ _ hit) (by simpa only [Path.poststate hit] using covered (k+1)) e
        have count : sendCountOn r e (k+1) = sendCountOn r e k+sentOn e a := by
          cases a with
          | send d m =>
            by_cases same : d = e <;> simp [sendCountOn,Word.count_succ,hit,sentOn,same]
          | _ => simp [sendCountOn,Word.count_succ,hit,sentOn]
        rw [Path.poststate hit,count]
        omega
  have cap := initial_port_credit_le run costs covered e
  unfold portCredit at balance cap
  omega

/-- Count real sends using a finite cover of all local estimates, without
fairness or restrictions on which events in the initialized prefix occur. -/
theorem sends_le_candidate_budget (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (covered : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * costs.card := by
  have countPlus : PointToPoint.sendCount r k + work G costs (r.stateAt k) ≤ work G costs (r.stateAt 0) := by
    induction k with
    | zero => simp [PointToPoint.sendCount]
    | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        have point := budget_step costs (run.2 _ _ _ hit) (by simpa only [Path.poststate hit] using covered (k+1))
        rw [sum_sentOn] at point
        rw [Path.poststate hit]
        cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit,charge] at ih point ⊢ <;> omega
  refine (Nat.le_add_right ..).trans (countPlus.trans ?_)
  unfold work
  calc
    _ ≤ ∑ _ : Edge, costs.card := by
      apply Finset.sum_le_sum
      intro e _
      exact initial_port_credit_le run costs covered e
    _ = _ := by simp

variable [Fintype Node]

omit [Fintype Edge] in
/-- Unit weights admit the zero-based range of hop counts as a candidate cover. -/
theorem unit_weight_candidate_cover (G : Wiring Node Edge) (w : Weights G)
    (unit : ∀ e, w.cost e = 1) :
    ∃ costs : Finset ℝ≥0, costs.card = Fintype.card Node ∧
      ∀ {root : Node} {r : Path (Config Node Edge) (Act Node Edge)},
        r.IsExecution (network G root w) →
          ∀ j i m, (node (r.stateAt j) i).distance = some m → m ∈ costs := by
  let embed : ℕ ↪ ℝ≥0 := ⟨fun n => (n : ℝ≥0), by
    intro a b eq
    change (a : ℝ≥0) = (b : ℝ≥0) at eq
    exact_mod_cast eq⟩
  let costs := (Finset.range (Fintype.card Node)).map embed
  refine ⟨costs,by simp [costs],?_⟩
  intro root r run j i m present
  obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs run j i).1 m present
  obtain ⟨len,distinct,value⟩ := path.length_and_cost
  have bounded := distinct.length_le_card
  rw [List.length_map,len] at bounded
  have sum_length (xs : List Edge) : (xs.map w.cost).sum = (xs.length : ℝ≥0) := by
    induction xs with
    | nil => simp
    | cons e tail ih =>
      simp [unit,ih,Nat.cast_succ,add_comm]
  rw [sum_length] at value
  exact Finset.mem_map.mpr ⟨edges.length,Finset.mem_range.mpr (by omega),value⟩

/-- Finite hop counts give at most one accepted estimate per hop count per
source. This counts actual sends on every initialized prefix. -/
theorem unit_weight_sends_le (run : r.IsExecution (network G root w))
    (unit : ∀ e, w.cost e = 1) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * Fintype.card Node := by
  obtain ⟨costs,card,cover⟩ := unit_weight_candidate_cover G w unit
  simpa only [card] using sends_le_candidate_budget run costs (cover run) k

end DistributedAlgorithms.AsyncBellmanFord
