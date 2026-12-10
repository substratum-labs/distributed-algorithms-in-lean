import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorEventBudget
import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorLatch

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- The projection bounds work actions, and the credit reserve bounds the
remaining control actions. The entire stop-free path has a finite end. -/
theorem eventually_no_detector_events (run : r.IsExecution (network G root w)) (live : NoStops r) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  obtain ⟨cap,bound⟩ := finite_detector_event_bound G root w
  refine ⟨cap,?_⟩
  intro j late
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    obtain ⟨labels,initialRun,len,clean⟩ := actual_prefix run live hit
    have extend := initialRun.snoc (run.2 _ _ _ hit)
    have noStop (i : Node) : .stop i ∉ labels++[a] := by
      intro member
      rcases List.mem_append.mp member with before | last
      · exact clean i before
      · have eq : (.stop i : Act Node Edge) = a := List.mem_singleton.mp last
        exact live j i t (eq.symm ▸ hit)
    have fits := bound _ _ _ run.1 extend noStop
    rw [List.length_append,List.length_singleton,len] at fits
    omega

theorem detector_eventually_quiescent (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ c, ¬ (tasks G root w).Enabled c (r.stateAt k) := by
  obtain ⟨k,done⟩ := eventually_no_detector_events fair.1 live
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  refine ⟨k,done,?_⟩
  intro c active
  rcases fair.2 c with progress | off
  · obtain ⟨j,later,a,t,hit,_⟩ := progress k
    rw [done j later] at hit
    contradiction
  · obtain ⟨j,later,disabled⟩ := off k
    exact disabled ((constant j later).symm ▸ active)

private theorem no_endpoint_activity {s : Config Node Edge}
    (quiet : ∀ c, ¬ (tasks G root w).Enabled c s) (i : Node) (job : Job G i) :
    ¬ (processTasks G root w i).Enabled job (localAt s i) := by
  intro active
  apply quiet ⟨.inl i,job⟩
  exact (family_task_enabled_iff (PointToPoint.compatible (endpoints G root w))
    (PointToPoint.localTasks (endpoints G root w) (processTasks G root w)) s (.inl i) job).2 active

private theorem no_in_transit {s : Config Node Edge}
    (quiet : ∀ c, ¬ (tasks G root w).Enabled c s) (e : Edge) :
    transit s e = [] := by
  by_contra nonempty
  apply quiet ⟨.inr e,()⟩
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root w))
    (PointToPoint.localTasks (endpoints G root w) (processTasks G root w)) s (.inr e) ()).2
  exact (LabeledFIFO.deliveryTask_enabled_iff (PointToPoint.port e)
    (fun m => (.receive e m : Act Node Edge)) (fun m => by simp [PointToPoint.port]) _).2 nonempty

private theorem no_waiting_work {s : Config Node Edge} (credits : CreditsGoToRoot G root s)
    (running : ∀ i, (localAt s i).work.stopped = false)
    (quiet : ∀ c, ¬ (tasks G root w).Enabled c s) (e : Edge) :
    (localAt s (G.source e)).work.pending e = [] := by
  let i := G.source e
  let former := localAt s i
  cases pending : former.work.pending e with
  | nil => rfl
  | cons m tail =>
    exfalso
    apply no_endpoint_activity quiet i (.inl ⟨e,rfl⟩)
    let next := {former with
      work := {former.work with pending := Function.update former.work.pending e tail}
      outstanding := Function.update former.outstanding e (former.outstanding e+1)}
    have busy := credits.ownsPending e (by change former.work.pending e ≠ []; simp [pending])
    refine ⟨.send e (.work m),next,?_,rfl,busy,running i,tail,pending,rfl⟩
    change taskOf G i (.send e (.work m)) = some (.inl ⟨e,rfl⟩)
    simp [taskOf,i]

private theorem no_waiting_ack {s : Config Node Edge}
    (running : ∀ i, (localAt s i).work.stopped = false)
    (quiet : ∀ c, ¬ (tasks G root w).Enabled c s) (e : Edge) :
    (localAt s (G.source e)).acknowledgments e = 0 := by
  by_contra! positive
  let i := G.source e
  apply no_endpoint_activity quiet i (.inr (.inl ⟨e,rfl⟩))
  refine ⟨.send e .acknowledgment,ackSent e (localAt s i),?_,rfl,running i,Nat.pos_of_ne_zero positive,rfl⟩
  change taskOf G i (.send e .acknowledgment) = some (.inr (.inl ⟨e,rfl⟩))
  simp [taskOf,i]

private noncomputable def descendants (G : Wiring Node Edge) (s : Config Node Edge) (i : Node) : Finset Node := by
  classical
  exact Finset.univ.filter fun j => Relation.ReflTransGen (parentRelation G s) i j

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem in_descendants {s : Config Node Edge} {i j : Node} :
    j ∈ descendants G s i ↔ Relation.ReflTransGen (parentRelation G s) i j := by
  classical
  simp [descendants]

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem child_descendants_lt {s : Config Node Edge} (tree : WellFounded (parentRelation G s))
    {p c : Node} (link : parentRelation G s p c) :
    (descendants G s c).card < (descendants G s p).card := by
  classical
  have subset : descendants G s c ⊆ descendants G s p :=
    fun _ below => in_descendants.mpr ((Relation.ReflTransGen.single link).trans (in_descendants.mp below))
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr ?_)
  refine ⟨p,in_descendants.mpr .refl,?_⟩
  intro reversed
  have path := in_descendants.mp reversed
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with equal | loop
  · subst c
    exact tree.irrefl.irrefl p link
  · exact tree.transGen.irrefl.irrefl p ((Relation.TransGen.single link).trans loop)

private theorem no_engagement_when_quiet {s : Config Node Edge}
    (credits : CreditsGoToRoot G root s) (rootParent : (localAt s root).engagesVia = none)
    (running : ∀ i, (localAt s i).work.stopped = false)
    (quiet : ∀ c, ¬ (tasks G root w).Enabled c s) :
    ∀ i, (localAt s i).engagesVia = none := by
  classical
  by_contra! bad
  let seen (n : Nat) := ∃ i, (localAt s i).engagesVia ≠ none ∧ (descendants G s i).card = n
  have someActive : ∃ n, seen n := by
    obtain ⟨i,active⟩ := bad
    exact ⟨_,i,active,rfl⟩
  obtain ⟨i,active,minimum⟩ := Nat.find_spec someActive
  have nonroot : i ≠ root := fun eq => active (eq.symm ▸ rootParent)
  have noChild : ∀ child, ¬ parentRelation G s i child := by
    rintro child ⟨e,source,parent⟩
    have childEngaged : (localAt s child).engagesVia ≠ none := by simp [parent]
    have smaller := child_descendants_lt credits.rootedOrder (show parentRelation G s i child from ⟨e,source,parent⟩)
    exact (not_lt_of_ge (Nat.find_min' someActive ⟨child,childEngaged,rfl⟩)) (smaller.trans_le minimum.le)
  have ready : readyToReturn G i (localAt s i) := by
    intro e source
    refine ⟨source ▸ no_waiting_work credits running quiet e,?_⟩
    have noHold : (localAt s (G.target e)).engagesVia ≠ some e :=
      fun held => noChild _ ⟨e,source,held⟩
    have ackZero := no_waiting_ack running quiet (G.reverse e)
    rw [G.source_reverse] at ackZero
    have debt := credits.exactCredit e
    unfold returnedCredit at debt
    rw [no_in_transit quiet e,no_in_transit quiet (G.reverse e),ite_eq_right noHold,ackZero] at debt
    simpa only [List.countP_nil,Nat.zero_add,source] using debt
  cases parent : (localAt s i).engagesVia with
  | none => exact active parent
  | some e =>
    apply no_endpoint_activity quiet i (.inr (.inr false))
    refine ⟨.internal i (),returnToParent G e (localAt s i),?_,rfl,nonroot,running i,ready,e,parent,rfl⟩
    change taskOf G i (.internal i ()) = some (.inr (.inr false))
    simp [taskOf]

/-- Every initialized weakly fair stop-free run performs an actual root
completion report, whose single occurrence certifies the exact distances. -/
theorem fair_reports_exactly_once (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k t, r.events.get? k = some (.respond root (),t) ∧
      (∀ j i u, r.events.get? j = some (.respond i (),u) → j = k ∧ i = root) ∧
      ∀ i, DistancesCorrect G root w (workState (r.stateAt k)) i := by
  obtain ⟨cut,_,quiet⟩ := detector_eventually_quiescent fair live
  let s := r.stateAt cut
  have credits := actual_credits fair.1 live cut
  have running := actual_running fair.1 live cut
  have closed := no_engagement_when_quiet credits (root_has_no_parent fair.1 cut) running quiet
  have ready : readyToReturn G root (localAt s root) := by
    intro e source
    refine ⟨source ▸ no_waiting_work credits running quiet e,?_⟩
    have ackZero := no_waiting_ack running quiet (G.reverse e)
    rw [G.source_reverse] at ackZero
    have debt := credits.exactCredit e
    unfold returnedCredit at debt
    rw [no_in_transit quiet e,no_in_transit quiet (G.reverse e),closed (G.target e),ackZero] at debt
    simpa only [List.countP_nil,reduceCtorEq,ite_false,Nat.zero_add,source] using debt
  have reported : (localAt s root).reported = true := by
    by_contra notYet
    have fresh : (localAt s root).reported = false := Bool.eq_false_of_not_eq_true notYet
    apply no_endpoint_activity quiet root (.inr (.inr true))
    refine ⟨.respond root (),{localAt s root with reported := true},?_,rfl,rfl,running root,ready,fresh,rfl⟩
    change taskOf G root (.respond root ()) = some (.inr (.inr true))
    simp [taskOf]
  obtain ⟨k,_,t,report⟩ := (reported_iff_occurred fair.1 cut).mp reported
  refine ⟨k,t,report,?_,(actual_report_correct fair.1 live report).2⟩
  intro j i u another
  have atRoot := (actual_report_no_work fair.1 live another).1
  subst i
  exact ⟨report_unique fair.1 another report,rfl⟩

end DistributedAlgorithms.AsyncBellmanFord.Detector
