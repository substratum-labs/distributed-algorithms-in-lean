import DistributedAlgorithms.IOA.AsyncBellmanFordStability
import Mathlib.Data.Fintype.BigOperators

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {w : Weights G} {root : Node}

private noncomputable def weightBetween (G : Wiring Node Edge) (w : Weights G) (u v : Node) : ℝ≥0 := by
  classical
  exact if u = v then 0 else
    if someEdge : ∃ e, G.source e = u ∧ G.target e = v then w.cost someEdge.choose else 0

omit [DecidableEq Edge] in
private theorem weightBetween_edge
    (simple : Function.Injective (fun e => (G.source e,G.target e))) (e : Edge)
    (apart : G.source e ≠ G.target e) :
    weightBetween G w (G.source e) (G.target e) = w.cost e := by
  unfold weightBetween
  rw [ite_eq_right apart]
  have someEdge : ∃ d, G.source d = G.source e ∧ G.target d = G.target e := ⟨e,rfl,rfl⟩
  rw [dite_eq_left someEdge]
  have identified : someEdge.choose = e :=
    simple (Prod.ext someEdge.choose_spec.1 someEdge.choose_spec.2)
  rw [identified]

private def routeEnd (start : Node) : List Node → Node
  | [] => start
  | i::rest => routeEnd i rest

private noncomputable def routeValue (G : Wiring Node Edge) (w : Weights G) (start : Node) :
    List Node → ℝ≥0
  | [] => 0
  | i::rest => weightBetween G w start i + routeValue G w i rest

omit [DecidableEq Node] in
private theorem routeEnd_append (start : Node) (xs ys : List Node) :
    routeEnd start (xs++ys) = routeEnd (routeEnd start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons i rest ih => exact ih i

omit [DecidableEq Edge] in
private theorem routeValue_append (G : Wiring Node Edge) (w : Weights G) (start : Node) (xs ys : List Node) :
    routeValue G w start (xs++ys) =
      routeValue G w start xs+routeValue G w (routeEnd start xs) ys := by
  induction xs generalizing start with
  | nil => simp [routeValue,routeEnd]
  | cons i rest ih => simp [routeValue,routeEnd,ih,add_assoc]

omit [DecidableEq Edge] in
private theorem routeValue_pad (G : Wiring Node Edge) (w : Weights G) (i : Node) (n : Nat) :
    routeValue G w i (List.replicate n i) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,routeValue,weightBetween,ih]

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem terminal_member {i : Node} {m : ℝ≥0} {edges visits}
    (path : SimpleCost G w root i m edges visits) : (i,m) ∈ visits := by
  cases path <;> simp

omit [DecidableEq Edge] in
private theorem routeEncoding (simple : Function.Injective (fun e => (G.source e,G.target e)))
    {i : Node} {m : ℝ≥0} {edges visits}
    (path : SimpleCost G w root i m edges visits) :
    ∃ xs : List Node, xs.length = edges.length ∧ routeEnd root xs = i ∧ routeValue G w root xs = m := by
  induction path with
  | start => exact ⟨[],rfl,rfl,rfl⟩
  | @extend e m edges visits past fresh ih =>
    obtain ⟨xs,length,ends,cost⟩ := ih
    have apart : G.source e ≠ G.target e := by
      intro eq
      exact fresh (eq ▸ List.mem_map.mpr ⟨_,terminal_member past,rfl⟩)
    refine ⟨xs++[G.target e],by simp [length],by rw [routeEnd_append,ends]; rfl,?_⟩
    rw [routeValue_append,ends,cost]
    simp [routeValue,weightBetween_edge simple e apart]

variable [Fintype Node]

/-- With one directed port per ordered endpoint pair, padding a simple
path by repeating its final vertex gives a fixed-size vertex word whose
cost is unchanged. This gives an explicit candidate cover for all runs. -/
theorem simple_graph_candidate_budget
    (simple : Function.Injective (fun e => (G.source e,G.target e))) :
    ∃ costs : Finset ℝ≥0, costs.card ≤ (Fintype.card Node)^(Fintype.card Node-1) ∧
      ∀ {r : Path (Config Node Edge) (Act Node Edge)}, r.IsExecution (network G root w) →
        ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs := by
  classical
  let width := Fintype.card Node-1
  let cost (f : Fin width → Node) := routeValue G w root (List.ofFn f)
  let costs := Finset.univ.image cost
  refine ⟨costs,?_ ,?_⟩
  · calc
      costs.card ≤ (Finset.univ : Finset (Fin width → Node)).card := Finset.card_image_le
      _ = _ := by simp [width]
  · intro r run k i m stored
    obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs run k i).1 m stored
    obtain ⟨xs,len,ends,value⟩ := routeEncoding simple path
    obtain ⟨length,distinct,_⟩ := path.length_and_cost
    have bounded := distinct.length_le_card
    rw [List.length_map,length,← len] at bounded
    have room : xs.length ≤ width := by dsimp [width]; omega
    let padded := xs ++ List.replicate (width-xs.length) i
    have paddedLength : padded.length = width := by
      simp only [padded,List.length_append,List.length_replicate]
      omega
    let model : Fin width → Node := fun j => padded[j.val]'(by rw [paddedLength]; exact j.isLt)
    have same : List.ofFn model = padded := by
      apply List.ext_getElem
      · simp [paddedLength]
      · intro j before within
        simp [model]
    apply Finset.mem_image.mpr
    refine ⟨model,Finset.mem_univ _,?_⟩
    change routeValue G w root (List.ofFn model) = m
    rw [same]
    simp [padded,routeValue_append,ends,value,routeValue_pad]

end DistributedAlgorithms.AsyncBellmanFord
