import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedWake
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedErasure
import DistributedAlgorithms.IOA.FairExtensionPrefix

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def OldParentsCorrect (G : Wiring Node Edge) (old : Node → Option Nat) (parents : Node → Option Edge) : Prop :=
  ∀ i d, old i = some (d+1) →
    ∃ e, parents i = some e ∧ G.target e = i ∧ old (G.source e) = some d

omit [DecidableEq Node] [DecidableEq Edge] in
theorem recorded_old_vertex_in_tree
    (oldExact : ∀ i d, old i = some d → i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents) {i : Node} {d : Nat} (known : old i = some d) :
    Relation.ReflTransGen (TreeEdge G parents) root i := by
  induction d generalizing i with
  | zero =>
    have zeroWalk := (oldExact i 0 known).1
    cases zeroWalk
    exact .refl
  | succ d ih =>
    obtain ⟨e,parent,target,prior⟩ := oldParents i d known
    exact .tail (ih prior) ⟨e,rfl,target,parent⟩

variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem erasure_does_not_introduce_stop {a : Act Node Edge} {i : Node}
    (stops : searchAction a = some (.stop i)) : a = .stop i := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j => cases Option.some.inj stops; rfl
  | internal | respond => contradiction
  | send d frame | receive d frame =>
    cases frame with
    | acknowledgment => contradiction
    | work job => cases job <;> simp [searchAction] at stops

/-- A finite prefix of the actual controlled run projects to a legal
prefix with all wake and acknowledgment actions erased. -/
theorem actual_prefix_projects (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∃ labels, Execution (HybridBFS.network G b old parents)
      (projectConfig G b old r.start) labels (projectConfig G b old (r.stateAt n)) ∧
        ∀ i, .stop i ∉ labels := by
  induction n with
  | zero => exact ⟨[],.nil _,by simp⟩
  | succ n ih =>
    obtain ⟨labels,prefixRun,nonstop⟩ := ih
    cases hit : r.events.get? n with
    | none =>
      refine ⟨labels,?_,nonstop⟩
      simpa [Path.stateAt,hit] using prefixRun
    | some event =>
      obtain ⟨a,t⟩ := event
      have projected := step_projects (run.2 _ _ _ hit) (actual_frontier_invariant run n)
      rw [Path.poststate hit]
      cases kept : searchAction a with
      | none =>
        simp only [kept] at projected
        exact ⟨labels,projected.symm ▸ prefixRun,nonstop⟩
      | some search =>
        simp only [kept] at projected
        refine ⟨labels++[search],prefixRun.snoc projected,?_⟩
        intro i stopped
        rw [List.mem_append,List.mem_singleton] at stopped
        rcases stopped with before | current
        · exact nonstop i before
        · exact live n i t ((erasure_does_not_introduce_stop (current ▸ kept)) ▸ hit)

private theorem no_search_frames {frames : List Frame} (noWork : frames.countP isWork = 0) :
    frames.filterMap searchFrame = [] := by
  induction frames with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | work job => simp [isWork] at noWork
    | acknowledgment =>
      have empty := ih (by simpa [isWork] using noWork)
      simpa [searchFrame] using empty

theorem report_projects_to_drained (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d → i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ (∀ v, project G b old v (node (r.stateAt n) v) = (node (r.stateAt n) v).search.work) ∧
      WorkDrained G (projectConfig G b old (r.stateAt n)) := by
  obtain ⟨atRoot,_,drained⟩ := actual_report_no_work run live report
  have physical (v : Node) :
      project G b old v (node (r.stateAt n) v) = (node (r.stateAt n) v).search.work := by
    by_cases frontier : old v = some b.base
    · have inTree := recorded_old_vertex_in_tree oldExact oldParents frontier
      have started := report_old_tree_started run live report inTree
      simp [project,DelayedSeed.project,frontier,started]
    · simp [project,DelayedSeed.project,frontier]
  refine ⟨atRoot,physical,?_⟩
  intro e
  obtain ⟨_,pending,_,wire⟩ := drained e
  change (project G b old (G.source e) (node (r.stateAt n) (G.source e))).pending e = [] ∧
    (transit (r.stateAt n) e).filterMap searchFrame = []
  rw [physical]
  exact ⟨pending,no_search_frames wire⟩

/-- The root's real report certifies exact depths through the next
radius and the actual minimum-hop parent of every new endpoint. The
result uses a legal finite work projection, so requires no fairness
assumption for this safety direction. -/
theorem actual_report_exact_with_parents (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧
      (∀ j d, (node (r.stateAt n) j).search.work.distance = some d ↔
        d ≤ b.limit ∧ j ∈ frontier G root d) ∧
      (∀ j d, old j = some d → (node (r.stateAt n) j).search.work.parent = parents j) ∧
      ∀ j d, b.base < d → (node (r.stateAt n) j).search.work.distance = some d →
        ∃ e p, (node (r.stateAt n) j).search.work.parent = some e ∧ G.target e = j ∧ p+1 = d ∧
          (node (r.stateAt n) (G.source e)).search.work.distance = some p := by
  obtain ⟨atRoot,physical,drained⟩ := report_projects_to_drained run live
    (fun j d has => ((oldExact j d).mp has).2) oldParents report
  obtain ⟨labels,projection,nonstop⟩ := actual_prefix_projects run live n
  obtain ⟨events,kept,legal,last⟩ := projection.exists_path
  let q := Path.ofList (projectConfig G b old r.start) events
  have workRun : q.IsExecution (HybridBFS.network G b old parents) := ⟨initial_projects run.1,legal⟩
  have ends : q.stateAt events.length = projectConfig G b old (r.stateAt n) := last
  have noStops : HybridBFS.NoStops q := by
    intro k j state event
    change events[k]? = some (.stop j,state) at event
    exact nonstop j (kept ▸ List.mem_map.mpr
      ⟨(.stop j,state),List.mem_iff_getElem?.mpr ⟨k,event⟩,rfl⟩)
  have quiet : WorkDrained G (q.stateAt events.length) := ends.symm ▸ drained
  have exactCut := drained_block_exact workRun noStops oldExact quiet
  have readProjection (j : Node) :
      (HybridBFS.node (q.stateAt events.length) j).search = (node (r.stateAt n) j).search.work := by
    rw [ends]
    exact physical j
  refine ⟨atRoot,?_,?_,?_⟩
  · intro j d
    simpa only [readProjection] using exactCut j d
  · intro j d known
    have keeps := (old_label_preserved workRun j known
      ((oldExact j d).mp known).1 events.length).2
    simpa only [readProjection] using keeps
  · intro j d deeper known
    have atWork : (HybridBFS.node (q.stateAt events.length) j).search.distance = some d := by
      rw [readProjection]
      exact known
    have witness := new_parent_is_shortest_at_exact_boundary workRun noStops
      (fun j d => (oldExact j d).mp) exactCut deeper atWork
    simpa only [readProjection] using witness


end DistributedAlgorithms.HybridBFS.Integrated

