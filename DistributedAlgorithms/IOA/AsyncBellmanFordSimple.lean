import DistributedAlgorithms.IOA.AsyncBellmanFordHistory
import Mathlib.Data.Set.Finite.List

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- The chronological witness stores each visited process's cost when it
obtained that prefix. Both the edges and the visits are in reverse order. -/
inductive SimpleCost (G : Wiring Node Edge) (w : Weights G) (root : Node) :
    Node → ℝ≥0 → List Edge → List (Node × ℝ≥0) → Prop
  | start : SimpleCost G w root root 0 [] [(root,0)]
  | extend {e : Edge} {m : ℝ≥0} {edges : List Edge} {visits : List (Node × ℝ≥0)} :
      SimpleCost G w root (G.source e) m edges visits →
      G.target e ∉ visits.map Prod.fst →
      SimpleCost G w root (G.target e) (m+w.cost e) (e::edges) ((G.target e,m+w.cost e)::visits)

omit [DecidableEq Node] [DecidableEq Edge] in
theorem SimpleCost.toWalk {i : Node} {m : ℝ≥0} {edges visits}
    (path : SimpleCost G w root i m edges visits) : WalkCost G w root i m := by
  induction path with
  | start => exact .zero
  | @extend e _ _ _ _ _ ih => exact .extend (e := e) ih

omit [DecidableEq Node] [DecidableEq Edge] in
theorem SimpleCost.length_and_cost {v : Node} {m : ℝ≥0} {edges : List Edge}
    {visits : List (Node × ℝ≥0)} (path : SimpleCost G w root v m edges visits) :
    visits.length = edges.length+1 ∧ (visits.map Prod.fst).Nodup ∧ (edges.map w.cost).sum = m := by
  induction path with
  | start => simp
  | @extend e m edges visits _ fresh prior =>
    obtain ⟨len,distinct,total⟩ := prior
    exact ⟨by simp [len],List.nodup_cons.mpr ⟨fresh,distinct⟩,by simp [total,add_comm]⟩

omit [DecidableEq Node] [DecidableEq Edge] in
theorem SimpleCost.visit_le {v : Node} {m : ℝ≥0} {edges : List Edge} {visits : List (Node × ℝ≥0)}
    (path : SimpleCost G w root v m edges visits) {u : Node} {c : ℝ≥0}
    (here : (u,c) ∈ visits) : c ≤ m := by
  induction path with
  | start =>
    have eq := List.mem_singleton.mp here
    cases eq
    exact le_rfl
  | @extend e m edges visits _ _ prior =>
    rcases List.mem_cons.mp here with eq | earlier
    · cases eq
      exact le_rfl
    · exact (prior earlier).trans le_self_add

def Evidence (G : Wiring Node Edge) (w : Weights G) (root : Node)
    (s : Config Node Edge) (i : Node) (m : ℝ≥0) : Prop :=
  ∃ edges visits, SimpleCost G w root i m edges visits ∧
    ∀ v cost, (v,cost) ∈ visits → ∃ saved ≤ cost, (node s v).distance = some saved

theorem Evidence.later (run : r.IsExecution (network G root w)) {i : Node} {m : ℝ≥0}
    {a b : Nat} (later : a ≤ b) (holds : Evidence G w root (r.stateAt a) i m) :
    Evidence G w root (r.stateAt b) i m := by
  obtain ⟨edges,visits,path,knows⟩ := holds
  refine ⟨edges,visits,path,?_⟩
  intro v cost inPath
  obtain ⟨old,below,actual⟩ := knows v cost inPath
  obtain ⟨new,smaller,present⟩ := distance_persists run later actual
  exact ⟨new,smaller.trans below,present⟩

private def StoresEvidence (G : Wiring Node Edge) (w : Weights G) (root : Node)
    (s : Config Node Edge) (i : Node) : Prop :=
  (∀ m, (node s i).distance = some m → Evidence G w root s i m) ∧
    (∀ e m, m ∈ (node s i).pending e → Evidence G w root s i m)

omit [DecidableEq Node] [DecidableEq Edge] in
/-- The accepted part of a tentative distance never returns to a node
already on its witness path. At each visit the state knew the prefix
cost, and the state can only decrease it. -/
theorem strict_extension {s : Config Node Edge} {e : Edge} {m : ℝ≥0}
    (ad : Evidence G w root s (G.source e) m)
    (shorter : improves (m+w.cost e) (node s (G.target e)).distance) :
    ∃ edges visits, SimpleCost G w root (G.source e) m edges visits ∧
      G.target e ∉ visits.map Prod.fst ∧
      ∀ v cost, (v,cost) ∈ visits → ∃ saved ≤ cost, (node s v).distance = some saved := by
  obtain ⟨edges,visits,path,knows⟩ := ad
  refine ⟨edges,visits,path,?_,knows⟩
  intro loop
  obtain ⟨⟨v,cost⟩,here,same⟩ := List.mem_map.mp loop
  change v = G.target e at same
  subst v
  obtain ⟨prior,below,stored⟩ := knows _ _ here
  have cheaper := path.visit_le here
  rw [stored] at shorter
  have strict : m+w.cost e < prior := shorter
  exact (not_lt_of_ge (below.trans (cheaper.trans le_self_add))) strict

theorem states_have_simple_costs (run : r.IsExecution (network G root w)) (k : Nat) :
    ∀ i, StoresEvidence G w root (r.stateAt k) i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have start (i : Node) : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
      have fromRoot : Evidence G w root (r.stateAt 0) root 0 := by
        refine ⟨[],[(root,0)],.start,?_⟩
        intro v cost occur
        have same := List.mem_singleton.mp occur
        cases same
        exact ⟨0,le_rfl,by rw [start]; simp only [initial,ite_true]⟩
      intro i
      unfold StoresEvidence
      by_cases atRoot : i = root
      · subst i
        rw [start]
        refine ⟨?_,?_⟩
        · intro m stored
          have eq : 0 = m := Option.some.inj (by simpa only [initial,ite_true] using stored)
          subst m
          exact fromRoot
        · intro e m queued
          simp only [initial,true_and] at queued
          split at queued
          · have eq : m = 0 := List.mem_singleton.mp queued
            subst m
            exact fromRoot
          · contradiction
      · rw [start]
        refine ⟨?_,?_⟩
        · intro m held
          simp only [initial,atRoot,ite_false,reduceCtorEq] at held
        · intro e m queued
          simp [initial,atRoot] at queued
    | succ k =>
      intro i
      cases hit : r.events.get? k with
      | none => simpa [Path.stateAt,hit] using ih k (Nat.lt_succ_self _) i
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        have before := ih k (Nat.lt_succ_self _) i
        have lift {m : ℝ≥0} (old : Evidence G w root (r.stateAt k) i m) : Evidence G w root t i m := by
          have after := old.later run (Nat.le_succ k)
          rwa [Path.poststate hit] at after
        rw [Path.poststate hit]
        unfold StoresEvidence
        by_cases here : owner G a = i
        · subst i
          have taken := owner_step move
          cases a <;> simp only [owner,localStep] at taken before lift ⊢
          case invoke _ x => exact x.elim
          case internal _ x => exact x.elim
          case respond _ x => exact x.elim
          case stop =>
            rw [taken.2]
            exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩
          case send e m =>
            obtain ⟨_,_,tail,contents,post⟩ := taken
            rw [post]
            refine ⟨fun v held => lift (before.1 v held),?_⟩
            intro d v queued
            by_cases same : d = e
            · subst d
              have prior : v ∈ (node (r.stateAt k) (G.source e)).pending e := by
                rw [contents]
                exact List.mem_cons_of_mem _ (by simpa using queued)
              exact lift (before.2 e v prior)
            · exact lift (before.2 d v (by simpa [Function.update_of_ne same] using queued))
          case receive e m =>
            have state := taken.2
            simp only [relax] at state
            split at state
            · rename_i improved
              have shorter := improved.2
              obtain ⟨j,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root w) r e run hit
              have sendMove := owner_step (run.2 _ _ _ sent)
              obtain ⟨_,_,tail,eq,_⟩ := sendMove
              have inOld : m ∈ (node (r.stateAt j) (G.source e)).pending e := by
                change (node (r.stateAt j) (G.source e)).pending e = m::tail at eq
                rw [eq]
                exact List.mem_cons_self
              have prior := ((ih j (by omega) (G.source e)).2 e m inOld).later run earlier.le
              obtain ⟨edges,visits,path,fresh,knows⟩ := strict_extension prior shorter
              have estimate : (node t (G.target e)).distance = some (m+w.cost e) := by rw [state]
              have learn : Evidence G w root t (G.target e) (m+w.cost e) := by
                refine ⟨e::edges,(G.target e,m+w.cost e)::visits,.extend path fresh,?_⟩
                intro v cost here
                rcases List.mem_cons.mp here with same | retained
                · cases same
                  exact ⟨m+w.cost e,le_rfl,estimate⟩
                · obtain ⟨prior,le,havePrior⟩ := knows v cost retained
                  obtain ⟨new,smaller,saved⟩ := distance_persists run (Nat.le_succ k) havePrior
                  rw [Path.poststate hit] at saved
                  exact ⟨new,smaller.trans le,saved⟩
              refine ⟨?_,?_⟩
              · intro new held
                rw [estimate] at held
                exact Option.some.inj held ▸ learn
              · intro d new queued
                rw [state] at queued
                simp only at queued
                split at queued
                · rw [List.mem_append,List.mem_singleton] at queued
                  rcases queued with old | same
                  · exact lift (before.2 d new old)
                  · exact same.symm ▸ learn
                · exact lift (before.2 d new queued)
            · rw [state]
              exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩
        · rw [other_node move here]
          exact ⟨fun m held => lift (before.1 m held),fun e m held => lift (before.2 e m held)⟩

theorem distance_has_walk (run : r.IsExecution (network G root w)) (k : Nat) (i : Node)
    {m : ℝ≥0} (estimate : (node (r.stateAt k) i).distance = some m) :
    WalkCost G w root i m := by
  obtain ⟨_,_,path,_⟩ := (states_have_simple_costs run k i).1 m estimate
  exact path.toWalk

section Finite

variable [Fintype Node] [Fintype Edge]

/-- A finite graph has a finite set of possible accepted distances,
even when individual link weights are arbitrary nonnegative reals. -/
theorem finite_candidate_values (G : Wiring Node Edge) (w : Weights G) :
    ∃ costs : Finset ℝ≥0, ∀ {root : Node} {r : Path (Config Node Edge) (Act Node Edge)},
      r.IsExecution (network G root w) → ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs := by
  classical
  let walkSet : Set (List Edge) := {xs | xs.length < Fintype.card Node}
  have finite : walkSet.Finite := List.finite_length_lt Edge (Fintype.card Node)
  let costs := finite.toFinset.image (fun xs => (xs.map w.cost).sum)
  refine ⟨costs,?_⟩
  intro root r run k i m known
  obtain ⟨edges,visits,witness,_⟩ := (states_have_simple_costs run k i).1 m known
  obtain ⟨length,distinct,value⟩ := witness.length_and_cost
  have card := distinct.length_le_card
  rw [List.length_map,length] at card
  exact Finset.mem_image.mpr ⟨edges,finite.mem_toFinset.mpr (show edges.length < Fintype.card Node by omega),value⟩

end Finite

end DistributedAlgorithms.AsyncBellmanFord
