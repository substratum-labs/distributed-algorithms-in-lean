import DistributedAlgorithms.IOA.AsyncSpanningTreeModel
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open IOA.PointToPoint (Endpoints)
open scoped NNReal

noncomputable section

variable {Node Edge : Type}

structure Weights (G : Wiring Node Edge) where
  cost : Edge → ℝ≥0
  reverse_cost : ∀ e, cost (G.reverse e) = cost e

structure Local (Edge : Type) where
  distance : Option ℝ≥0
  parent : Option Edge
  pending : Edge → List ℝ≥0
  stopped : Bool

abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge ℝ≥0 Empty Empty Empty
abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge ℝ≥0

variable [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node) (w : Weights G)

def initial (i : Node) : Local Edge where
  distance := if i = root then some 0 else none
  parent := none
  pending e := if i = root ∧ G.source e = i then [0] else []
  stopped := false

def improves (trial : ℝ≥0) : Option ℝ≥0 → Prop
  | none => True
  | some best => trial < best

instance (trial : ℝ≥0) (best : Option ℝ≥0) : Decidable (improves trial best) :=
  match best with
  | none => isTrue trivial
  | some n => inferInstanceAs (Decidable (trial < n))

/-- Reception uses the advertised distance plus the incoming edge cost.
An actual improvement updates the parent and appends the new estimate to
each outgoing port other than the immediate reverse. -/
def relax (i : Node) (e : Edge) (advertised : ℝ≥0) (s : Local Edge) : Local Edge :=
  let candidate := advertised + w.cost e
  if s.stopped = false ∧ improves candidate s.distance then
    {s with
      distance := some candidate
      parent := some e
      pending := fun d => if G.source d = i ∧ d ≠ G.reverse e then s.pending d ++ [candidate] else s.pending d}
  else s

def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e m,t =>
    G.source e = i ∧ s.stopped = false ∧ ∃ tail, s.pending e = m::tail ∧
      t = {s with pending := (Function.update s.pending e tail)}
  | .receive e m,t => G.target e = i ∧ t = relax G w i e m s
  | .stop j,t => j = i ∧ t = {s with stopped := true}
  | .invoke _ x,_ | .internal _ x,_ | .respond _ x,_ => nomatch x

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = initial G root i
  step := localStep G w i
  initialized := ⟨_,rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop j =>
      obtain ⟨rfl,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener]
    | send e _ | receive e _ =>
      obtain ⟨here,_⟩ := step
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | send =>
      simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have here : j = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩
    | receive e m =>
      have here : G.target e = i := by
        simpa [PointToPoint.role,PointToPoint.control,PointToPoint.listener] using role
      exact ⟨_,here,rfl⟩

def endpoints : Endpoints G.toTopology (fun _ => Local Edge) ℝ≥0 Empty Empty Empty :=
  ⟨process G root w,fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root w)

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root w i) where
  Task := {e : Edge // G.source e = i}
  member port a := match a with
    | .send e _ => e = port.val
    | _ => False
  nonempty port := ⟨.send port.val 0,rfl⟩
  covers a := by
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      split <;> simp
    | send e m =>
      have localIff : LocallyControlled (process G root w i) (.send e m) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨⟨e,here⟩,rfl⟩
      · rintro ⟨port,rfl⟩
        exact port.property
  disjoint := by
    intro c d a hc hd
    cases a with
    | send e _ => exact Subtype.ext (hc.symm.trans hd)
    | receive | stop | invoke | respond | internal => exact hc.elim

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root w) :=
  PointToPoint.tasks (endpoints G root w) (processTasks G root w)

/-- A real-valued cost witness on a directed walk. Runtime messages
carry only the cost scalar. This is proof data. -/
inductive WalkCost (source : Node) : Node → ℝ≥0 → Prop
  | zero : WalkCost source source 0
  | extend {e : Edge} {distance : ℝ≥0} :
      WalkCost source (G.source e) distance → WalkCost source (G.target e) (distance + w.cost e)

theorem local_distance_nonincreasing {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G w i s a t) {distance : ℝ≥0} (prior : s.distance = some distance) :
    ∃ later ≤ distance, t.distance = some later := by
  cases a with
  | invoke _ x | internal _ x | respond _ x => exact x.elim
  | stop => rw [step.2]; exact ⟨distance,le_rfl,prior⟩
  | send =>
    obtain ⟨_,_,tail,_,post⟩ := step
    rw [post]
    exact ⟨distance,le_rfl,prior⟩
  | receive e m =>
    rw [step.2,relax]
    split
    · rename_i shorter
      have below := shorter.2
      rw [prior] at below
      have lt : m+w.cost e < distance := below
      exact ⟨m+w.cost e,lt.le,rfl⟩
    · exact ⟨distance,le_rfl,prior⟩

theorem local_relaxation {i : Node} {s t : Local Edge} {e : Edge} {m : ℝ≥0}
    (step : localStep G w i s (.receive e m) t) (running : s.stopped = false) :
    ∃ later ≤ m+w.cost e, t.distance = some later := by
  rw [step.2,relax]
  split
  · exact ⟨m+w.cost e,le_rfl,rfl⟩
  · rename_i unchanged
    have notBetter : ¬ improves (m+w.cost e) s.distance := fun better => unchanged ⟨running,better⟩
    cases old : s.distance with
    | none => exact (notBetter (by rw [old]; trivial)).elim
    | some distance =>
      have le : distance ≤ m+w.cost e := le_of_not_gt (by simpa [old,improves] using notBetter)
      exact ⟨distance,le,rfl⟩

end
end DistributedAlgorithms.AsyncBellmanFord
