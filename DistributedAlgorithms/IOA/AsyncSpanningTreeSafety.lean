import DistributedAlgorithms.IOA.AsyncSpanningTreeModel
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)

def owner (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .invoke i _ | .internal i _ | .stop i | .respond i _ => i

theorem owner_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) :
    localStep G root (owner G a) (node s (owner G a)) a (node t (owner G a)) := by
  have step : Participates (process G root (owner G a)) (node s (owner G a)) a
      (node t (owner G a)) := move.2 (.inl (owner G a))
  cases a <;>
    simpa [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      using step

theorem other_node {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) {i : Node} (other : owner G a ≠ i) :
    node t i = node s i := by
  have step : Participates (process G root i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;>
    simp_all [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

theorem step_parent_persists {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) {i : Node} {e : Edge}
    (before : (node s i).parent = some e) : (node t i).parent = some e := by
  by_cases same : owner G a = i
  · subst i
    exact local_parent_persists G root (owner_step move) before
  · rw [other_node move same]
    exact before

/-- An instruction changing a parent can only be a search delivery from
the newly named predecessor, at a process with no previous parent. -/
theorem new_parent_from_search {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) {i : Node} {e : Edge}
    (after : (node t i).parent = some e) (fresh : (node s i).parent = none) :
    a = .receive e () ∧ G.target e = i ∧ i ≠ root := by
  by_cases same : owner G a = i
  · subst i
    have taken := owner_step move
    cases a <;> simp only [owner,localStep] at taken after fresh ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case send => rw [taken.2.2.2.2.2,fresh] at after; contradiction
    case respond => rw [taken.2.2.2.2.2,fresh] at after; contradiction
    case stop => rw [taken.2,fresh] at after; contradiction
    case receive incoming packet =>
      cases packet
      rw [taken.2,takeSearch] at after
      split at after
      · rw [fresh] at after
        contradiction
      · rename_i legal
        have different : G.target incoming ≠ root := fun same => legal (Or.inr (Or.inl same))
        have equal : incoming = e := Option.some.inj after
        subst incoming
        exact ⟨rfl,rfl,different⟩
  · rw [other_node move same,fresh] at after
    contradiction

theorem parent_persists {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) {i : Node} {e : Edge} {a b : Nat}
    (order : a ≤ b) (before : (node (r.stateAt a) i).parent = some e) :
    (node (r.stateAt b) i).parent = some e := by
  induction order with
  | refl => exact before
  | @step k _ earlier =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using earlier
    | some event =>
      obtain ⟨label,t⟩ := event
      rw [Path.poststate hit]
      exact step_parent_persists (run.2 _ _ _ hit) earlier

/-- Following the fixed parent of a process reaches the distinguished root.
The edges are the ones actually recorded by receivers. -/
inductive ParentPath (G : Wiring Node Edge) (root : Node) (parent : Node → Option Edge) : Node → Prop
  | base : ParentPath G root parent root
  | link {i : Node} {e : Edge} :
      parent i = some e → ParentPath G root parent (G.source e) → ParentPath G root parent i

omit [DecidableEq Node] [DecidableEq Edge] in
theorem ParentPath.lift {p q : Node → Option Edge}
    (retains : ∀ i e, p i = some e → q i = some e) {i : Node}
    (path : ParentPath G root p i) : ParentPath G root q i := by
  induction path with
  | base => exact .base
  | link here _ earlier => exact .link (retains _ _ here) earlier

/-- Each new parent is justified by a real strictly earlier FIFO send.
The sender was already discovered when it sent that search. -/
theorem parent_paths {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) (k : Nat) :
    (node (r.stateAt k) root).parent = none ∧
    (∀ i e, (node (r.stateAt k) i).parent = some e → G.target e = i) ∧
    ∀ i, discovered root i (node (r.stateAt k) i) →
      ParentPath G root (fun j => (node (r.stateAt k) j).parent) i := by
  induction k with
  | zero =>
    have start (i : Node) : node (r.stateAt 0) i = initial := run.1 (.inl i)
    refine ⟨by rw [start]; rfl,?_,?_⟩
    · intro i e recorded
      rw [start] at recorded
      contradiction
    · intro i startAt
      rw [start] at startAt
      have same : i = root := by simpa [discovered,initial] using startAt
      subst i
      exact .base
  | succ k ih =>
    obtain ⟨rootFree,ports,rooted⟩ := ih
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using And.intro rootFree (And.intro ports rooted)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      have transform {i : Node} {e : Edge} (here : (node t i).parent = some e) :
          (node (r.stateAt k) i).parent = some e ∨
            (a = .receive e () ∧ G.target e = i ∧ i ≠ root) := by
        cases before : (node (r.stateAt k) i).parent with
        | none => exact Or.inr (new_parent_from_search move here before)
        | some old =>
          have eq : some e = some old := here.symm.trans (step_parent_persists move before)
          exact Or.inl eq.symm
      refine ⟨?_,?_,?_⟩
      · cases new : (node t root).parent with
        | none => rfl
        | some e =>
          rcases transform new with before | fresh
          · rw [rootFree] at before
            contradiction
          · exact (fresh.2.2 rfl).elim
      · intro i e recorded
        rcases transform recorded with before | fresh
        · exact ports _ _ before
        · exact fresh.2.1
      · intro i active
        rcases active with rfl | found
        · exact .base
        have liftAt (j : Node) (known : discovered root j (node (r.stateAt k) j)) :
            ParentPath G root (fun j => (node t j).parent) j :=
          (rooted j known).lift (fun _ _ old => step_parent_persists move old)
        obtain ⟨edge,recorded⟩ := Option.isSome_iff_exists.mp found
        rcases transform recorded with before | fresh
        · exact liftAt i (Or.inr (Option.isSome_iff_exists.mpr ⟨edge,before⟩))
        · have recv : r.events.get? k = some (.receive edge (),t) := fresh.1 ▸ hit
          obtain ⟨j,prior,v,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
            (endpoints G root) r edge run recv
          have sourceReady : discovered root (G.source edge) (node (r.stateAt j) (G.source edge)) :=
            (owner_step (run.2 _ _ _ sent)).2.2.1
          have holds : discovered root (G.source edge) (node (r.stateAt k) (G.source edge)) := by
            rcases sourceReady with base | old
            · exact Or.inl base
            · obtain ⟨e,before⟩ := Option.isSome_iff_exists.mp old
              exact Or.inr (Option.isSome_iff_exists.mpr ⟨e,parent_persists run prior.le before⟩)
          exact .link recorded (liftAt _ holds)

def ParentRel (G : Wiring Node Edge) (parent : Node → Option Edge) (p i : Node) : Prop :=
  ∃ e, parent i = some e ∧ G.source e = p

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem ParentPath.accessible {parent : Node → Option Edge}
    (rootFree : parent root = none) {i : Node} (path : ParentPath G root parent i) :
    Acc (ParentRel G parent) i := by
  induction path with
  | base =>
    constructor
    rintro p ⟨e,here,_⟩
    rw [rootFree] at here
    contradiction
  | link here _ prior =>
    constructor
    rintro p ⟨e,atP,rfl⟩
    have same := Option.some.inj (here.symm.trans atP)
    subst e
    exact prior

omit [DecidableEq Node] [DecidableEq Edge] in
theorem ParentPath.discovered {s : Config Node Edge} {i : Node}
    (path : ParentPath G root (fun j => (node s j).parent) i) : discovered root i (node s i) := by
  cases path with
  | base => exact Or.inl rfl
  | link found _ => exact Or.inr (Option.isSome_iff_exists.mpr ⟨_,found⟩)

theorem parent_is_discovered {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) {k : Nat} {i : Node} {e : Edge}
    (recorded : (node (r.stateAt k) i).parent = some e) :
    discovered root (G.source e) (node (r.stateAt k) (G.source e)) := by
  obtain ⟨rootFree,_,paths⟩ := parent_paths run k
  have active : discovered root i (node (r.stateAt k) i) :=
    Or.inr (Option.isSome_iff_exists.mpr ⟨e,recorded⟩)
  have path := paths i active
  cases path with
  | base => rw [rootFree] at recorded; contradiction
  | link atParent earlier =>
    have eq := Option.some.inj (atParent.symm.trans recorded)
    subst e
    exact earlier.discovered

/-- The parent relation is acyclic on every legal execution prefix. -/
theorem parent_wellFounded {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root)) (k : Nat) :
    WellFounded (ParentRel G (fun j => (node (r.stateAt k) j).parent)) := by
  obtain ⟨rootFree,_,paths⟩ := parent_paths run k
  constructor
  intro i
  cases found : (node (r.stateAt k) i).parent with
  | none =>
    constructor
    rintro p ⟨e,here,_⟩
    change (node (r.stateAt k) i).parent = some e at here
    rw [found] at here
    contradiction
  | some e =>
    exact ParentPath.accessible
      (parent := fun j => (node (r.stateAt k) j).parent) rootFree
      (paths i (Or.inr (Option.isSome_iff_exists.mpr ⟨e,found⟩)))

end DistributedAlgorithms.AsyncSpanningTree
