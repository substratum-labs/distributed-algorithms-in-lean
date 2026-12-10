import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorTree
import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorProjection
import DistributedAlgorithms.IOA.AsyncBellmanFordTimedWalk
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.IOA.FairExtensionPrefix

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem work_labels_stop_free {labels : List (Act Node Edge)}
    (clean : ∀ i, .stop i ∉ labels) :
    ∀ i, (.stop i : AsyncBellmanFord.Act Node Edge) ∉ labels.filterMap workAction := by
  intro i hit
  obtain ⟨a,member,projects⟩ := List.mem_filterMap.mp hit
  cases a with
  | invoke _ x => exact x.elim
  | internal | respond => simp [workAction] at projects
  | stop j =>
    have same : j = i := by
      have eq : (.stop j : AsyncBellmanFord.Act Node Edge) = .stop i := Option.some.inj projects
      exact PointToPoint.Action.stop.inj eq
    exact clean i (same ▸ member)
  | send e frame | receive e frame =>
    cases frame <;> simp [workAction] at projects

private theorem no_work_frames {xs : List Frame} (none : xs.countP isWork = 0) :
    xs.filterMap frameValue = [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | work m => simp [List.countP_cons,isWork] at none
    | acknowledgment =>
      simp only [List.countP_cons,isWork,Bool.false_eq_true,ite_false,Nat.add_zero] at none
      simpa only [List.filterMap_cons,frameValue] using ih none

theorem actual_prefix {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r)
    {n : Nat} {a : Act Node Edge} {t : Config Node Edge} (event : r.events.get? n = some (a,t)) :
    ∃ labels, Execution (network G root w) r.start labels (r.stateAt n) ∧
      labels.length = n ∧ ∀ j, .stop j ∉ labels := by
  let events := r.events.finiteCut n
  let q := Path.ofList r.start events
  have eqEvent (k : Nat) (pre : k < n) : q.events.get? k = r.events.get? k := by
    simp [q,Path.ofList,Word.ofList,events,Word.get?_finiteCut,pre]
  have len : events.length = n := by
    apply le_antisymm
    · have gone : events[n]? = none := by simp [events,Word.get?_finiteCut]
      exact List.getElem?_eq_none_iff.mp gone
    · by_contra! less
      have gone : r.events.get? events.length = none := by
        have endList : events[events.length]? = none := List.getElem?_length _
        change (r.events.finiteCut n)[events.length]? = none at endList
        rw [Word.get?_finiteCut,ite_eq_left less] at endList
        exact endList
      rw [r.events.none_of_le gone less.le] at event
      contradiction
  have legal : q.Legal (network G root w) := by
    intro k a u hit
    change events[k]? = some (a,u) at hit
    have pre := (List.getElem?_eq_some_iff.mp hit).1
    rw [len] at pre
    change q.events.get? k = some (a,u) at hit
    rw [eqEvent k pre] at hit
    rw [Path.stateAt_eq_of_prefix (r := q) (q := r) rfl k (fun j earlier => eqEvent j (earlier.trans pre))]
    exact run.2 k a u hit
  have finish : q.stateAt events.length = r.stateAt n := by
    rw [len]
    exact Path.stateAt_eq_of_prefix (r := q) (q := r) rfl n eqEvent
  refine ⟨events.map Prod.fst,finish ▸ Path.toExecution legal rfl,by simpa using len,?_⟩
  intro j member
  obtain ⟨⟨a,u⟩,contains,eq⟩ := List.mem_map.mp member
  change a = .stop j at eq
  subst a
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp contains
  have pre := (List.getElem?_eq_some_iff.mp hit).1
  rw [len] at pre
  change q.events.get? k = some (.stop j,u) at hit
  exact live k j u ((eqEvent k pre).symm.trans hit)

variable [Fintype Node] [Fintype Edge]

private theorem work_tasks_disabled {s : AsyncBellmanFord.Config Node Edge}
    (pending : ∀ e, (AsyncBellmanFord.node s (G.source e)).pending e = [])
    (channel : ∀ e, (show List ℝ≥0 from s (.inr e)) = []) :
    ∀ c, ¬ (AsyncBellmanFord.tasks G root w).Enabled c s := by
  intro c
  rcases c with ⟨component,job⟩
  have enabled := family_task_enabled_iff
    (PointToPoint.compatible (AsyncBellmanFord.endpoints G root w))
    (PointToPoint.localTasks (AsyncBellmanFord.endpoints G root w) (AsyncBellmanFord.processTasks G root w))
    s component job
  intro active
  have localOn := enabled.mp active
  cases component with
  | inr e =>
    cases job
    have nonempty := (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
      (fun m => (.receive e m : AsyncBellmanFord.Act Node Edge)) (fun m => by simp [PointToPoint.port])
      (s (.inr e))).mp localOn
    exact nonempty (channel e)
  | inl i =>
    obtain ⟨port,source⟩ := job
    obtain ⟨a,t,member,move⟩ := localOn
    change (AsyncBellmanFord.processTasks G root w i).member ⟨port,source⟩ a at member
    cases a <;> simp only [AsyncBellmanFord.processTasks] at member
    case send e m =>
      subst e
      change AsyncBellmanFord.localStep G w i _ (.send port m) t at move
      obtain ⟨_,_,tail,queued,_⟩ := move
      change (AsyncBellmanFord.node s i).pending port = m::tail at queued
      rw [← source,pending] at queued
      contradiction

/-- An actual completion report certifies the original protocol's shortest
distances. Erasing acknowledgments from the finite prefix yields a fair
terminal execution of the original algorithm. -/
theorem actual_report_correct {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧ ∀ j, DistancesCorrect G root w (workState (r.stateAt n)) j := by
  obtain ⟨atRoot,done⟩ := actual_report_no_work run live report
  obtain ⟨labels,cut,_,clean⟩ := actual_prefix run live report
  obtain ⟨events,kept,legal,last⟩ := (finite_execution_projects cut).exists_path
  let q := Path.ofList (workState r.start) events
  have ends : q.stateAt events.length = workState (r.stateAt n) := last
  have past (k : Nat) (later : events.length ≤ k) : q.events.get? k = none :=
    List.getElem?_eq_none later
  have stays (k : Nat) (later : events.length ≤ k) : q.stateAt k = workState (r.stateAt n) := by
    induction later with
    | refl => exact ends
    | @step k before ih => simp [Path.stateAt,past k before,ih]
  have disabled := work_tasks_disabled (root := root) (w := w) (s := workState (r.stateAt n)) (fun e => (done e).1)
    (fun e => no_work_frames (done e).2)
  have fair : q.IsFairExecution (AsyncBellmanFord.tasks G root w) := by
    refine ⟨⟨initial_projects run.1,legal⟩,fun c => Or.inr ?_⟩
    intro k
    refine ⟨max k events.length,le_max_left _ _,?_⟩
    change ¬ (AsyncBellmanFord.tasks G root w).Enabled c (q.stateAt (max k events.length))
    rw [stays _ (le_max_right _ _)]
    exact disabled c
  have noStops : AsyncBellmanFord.NoStops q := by
    intro k j state hit
    change events[k]? = some (.stop j,state) at hit
    exact work_labels_stop_free clean j (kept ▸ List.mem_map.mpr
      ⟨(.stop j,state),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
  obtain ⟨anchor,correct⟩ := fair_converges_to_shortest fair noStops
  refine ⟨atRoot,?_⟩
  intro j
  have result := correct (max anchor events.length) (le_max_left _ _) j
  rw [stays _ (le_max_right _ _)] at result
  exact result

end DistributedAlgorithms.AsyncBellmanFord.Detector
