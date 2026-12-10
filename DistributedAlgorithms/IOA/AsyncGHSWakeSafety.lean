import DistributedAlgorithms.IOA.AsyncGHSBranch
import DistributedAlgorithms.IOA.AsyncGHSCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

structure WeightedLinks (Node Port : Type) extends Links Node Port where
  graph : SimpleGraph Node
  edgeWeight : Sym2 Node → Nat
  adjacent_iff : ∀ u v, graph.Adj u v ↔ ∃ p, source p = u ∧ target p = v
  correct_weight : ∀ p, weight p = edgeWeight s(source p, target p)

variable {Node Port : Type} [DecidableEq Port] [DecidableEq Node]
variable {G : Links Node Port}

/-- A branch bit at a particular physical endpoint, rather than a claim about
the other endpoint's current state. -/
def HasBranch (s : Config Node Port) (i : Node) (p : Port) : Prop :=
  (s (.inl i)).status p = .branch

theorem network_keeps_branch {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) {i p} (prior : HasBranch s i p) :
    HasBranch t i p := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · simpa only [HasBranch, part] using prior
  · exact local_step_keeps part p prior

theorem branch_persists {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {i p m n} (before : m ≤ n)
    (prior : HasBranch (r.stateAt m) i p) : HasBranch (r.stateAt n) i p := by
  induction before with
  | refl => exact prior
  | @step k _ ih =>
    cases hit : r.events.get? k with
    | none => simpa only [Path.stateAt, hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      simpa only [Path.stateAt, hit] using network_keeps_branch (run k a t hit) ih

variable [Fintype Node] (W : WeightedLinks Node Port)

omit [DecidableEq Port] [DecidableEq Node] in
/-- The wakeup selection is a cut selection for the singleton at the source.
This is the graph certificate used when the local wake operation emits its
first Connect. -/
theorem least_incident_safe {i : Node} {p : Port} {T : SimpleGraph Node}
    (picked : least W.weight (W.incident i) = some p)
    (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) :
    T.Adj i (W.target p) := by
  have spec := least_spec W.weight picked
  have source : W.source p = i := (W.incident_exact i p).mp spec.1
  have edge : W.graph.Adj i (W.target p) := (W.adjacent_iff ..).2 ⟨p,source,rfl⟩
  have dest : W.target p ∉ ({i} : Set Node) := by
    simpa only [Set.mem_singleton_iff] using edge.ne.symm
  apply lightest_cut_edge_mem optimal distinct {i} (by simp) dest edge
  intro x y hx _ adj
  have same : x = i := hx
  subst x
  obtain ⟨q, qsrc, qdst⟩ := (W.adjacent_iff ..).1 adj
  have lighter := spec.2 q ((W.incident_exact i q).mpr qsrc)
  rw [W.correct_weight, W.correct_weight, source, qsrc, qdst] at lighter
  exact lighter

theorem wake_new_branch_witness {ports : List Port} {weight : Port → Nat}
    {s : State Port} {p : Port}
    (new : (wake ports weight s).status p = .branch)
    (old : s.status p ≠ .branch) :
    s.phase = .asleep ∧ least weight ports = some p := by
  unfold wake at new
  split at new
  · rename_i asleep
    split at new
    · exact False.elim (old new)
    · rename_i e selected
      by_cases same : p = e
      · exact ⟨asleep, same.symm ▸ selected⟩
      · exact False.elim (old (by simpa [emit, select, same] using new))
  · exact False.elim (old new)

omit [DecidableEq Node] in
theorem wake_input_new_branch_safe {i : Node} {p : Port} {s t : State Port} {T : SimpleGraph Node}
    (step : localStep W.toLinks i s (.invoke i ()) t)
    (new : t.status p = .branch) (prior : s.status p ≠ .branch)
    (optimal : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) :
    T.Adj i (W.target p) := by
  obtain ⟨_, rfl⟩ := step
  unfold wakeInput at new
  split at new
  · exact False.elim (prior new)
  · exact least_incident_safe W (wake_new_branch_witness new prior).2 optimal distinct


end DistributedAlgorithms.GHS.Protocol

