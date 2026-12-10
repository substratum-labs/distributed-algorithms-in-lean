import DistributedAlgorithms.IOA.AsyncSpanningTreeReach

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA
variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem report_effect {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) (i : Node) :
    (node t i).reported =
      (match a with
      | .respond j _ => if j = i then true else (node s i).reported
      | _ => (node s i).reported) := by
  by_cases same : owner G a = i
  · subst i
    have taken := owner_step move
    cases a <;> simp only [owner,localStep] at taken ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case stop => rw [taken.2]
    case respond => rw [taken.2.2.2.2.2]; simp
    case send => rw [taken.2.2.2.2.2]
    case receive =>
      rw [taken.2,takeSearch]
      split <;> rfl
  · rw [other_node move same]
    cases a <;> simp_all [owner]

private theorem no_report_flag (run : r.IsExecution (network G root)) (i : Node)
    (noReport : ∀ k e t, r.events.get? k ≠ some (.respond i e,t)) (k : Nat) :
    (node (r.stateAt k) i).reported = false := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial := run.1 (.inl i)
    rw [start]
    rfl
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,report_effect (run.2 _ _ _ hit)]
      cases a <;> simp only
      case respond j e =>
        have different : j ≠ i := by
          intro eq
          subst j
          exact noReport k e t hit
        simpa [different] using prior
      all_goals exact prior

private theorem reported_persists (run : r.IsExecution (network G root)) (i : Node)
    {k j : Nat} (later : k ≤ j) (earlier : (node (r.stateAt k) i).reported = true) :
    (node (r.stateAt j) i).reported = true := by
  induction later with
  | refl => exact earlier
  | @step n _ prior =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,report_effect (run.2 _ _ _ hit)]
      cases a <;> simp [prior]

theorem report_once (run : r.IsExecution (network G root)) {i : Node} {j k : Nat}
    {e d : Edge} {s t : Config Node Edge}
    (first : r.events.get? j = some (.respond i e,s))
    (second : r.events.get? k = some (.respond i d,t)) : j = k := by
  have neverLater {j k : Nat} {e d : Edge} {s t : Config Node Edge} (early : j < k)
      (first : r.events.get? j = some (.respond i e,s))
      (second : r.events.get? k = some (.respond i d,t)) : False := by
    have set : (node (r.stateAt (j+1)) i).reported = true := by
      rw [Path.poststate first,report_effect (run.2 _ _ _ first)]
      simp
    have locked := reported_persists run i (Nat.succ_le_of_lt early) set
    have openFlag : (node (r.stateAt k) i).reported = false := (owner_step (run.2 _ _ _ second)).2.2.2.1
    rw [locked] at openFlag
    contradiction
  rcases lt_trichotomy j k with early | equal | late
  · exact (neverLater early first second).elim
  · exact equal
  · exact (neverLater late second first).elim

variable [Countable Node] [Countable Edge]

/-- A reachable nonroot process makes a single actual parent report,
and its parent remains the reported incident edge. -/
theorem parent_report (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (i : Node) (nonRoot : i ≠ root) (reaches : Relation.ReflTransGen (Neighbor G) root i) :
    ∃ j e t, r.events.get? j = some (.respond i e,t) ∧ G.target e = i ∧
      (∀ k ≥ j, (node (r.stateAt k) i).parent = some e) ∧
      ∀ k d q, r.events.get? k = some (.respond i d,q) → k = j := by
  have existsReport : ∃ j e t, r.events.get? j = some (.respond i e,t) := by
    classical
    by_contra! absent
    obtain ⟨k,discoveredAt⟩ := connected_discovered fair live i reaches
    have someParent := discoveredAt.resolve_left nonRoot
    obtain ⟨e,parent⟩ := Option.isSome_iff_exists.mp someParent
    let job : (processTasks G root i).Task := .inr e
    let task : (tasks G root).Task := ⟨.inl i,job⟩
    have enabled (j : Nat) (past : k ≤ j) : (tasks G root).Enabled task (r.stateAt j) := by
      apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
        (PointToPoint.localTasks (endpoints G root) (processTasks G root)) (r.stateAt j)
        (.inl i) job).mpr
      exact ⟨.respond i e, {node (r.stateAt j) i with reported := true},⟨rfl,rfl⟩,
        rfl,nonRoot,never_stopped fair.1 live j i,no_report_flag fair.1 i absent j,
        parent_persists fair.1 past parent,rfl⟩
    rcases fair.2 task with occurs | disabled
    · obtain ⟨j,_,a,t,hit,member⟩ := occurs k
      cases a with
      | respond v d =>
        obtain ⟨_,rfl⟩ := member
        exact absent j d t hit
      | send d _ =>
        obtain ⟨port,impossible,_⟩ := member
        change Sum.inr e = Sum.inl port at impossible
        contradiction
      | receive | invoke | stop | internal => exact member.elim
    · obtain ⟨j,later,off⟩ := disabled k
      exact off (enabled j later)
  obtain ⟨j,e,t,hit⟩ := existsReport
  have parent : (node (r.stateAt j) i).parent = some e := (owner_step (fair.1.2 _ _ _ hit)).2.2.2.2.1
  exact ⟨j,e,t,hit,(parent_paths fair.1 j).2.1 _ _ parent,
    fun _ past => parent_persists fair.1 past parent,fun _ _ _ seen => report_once fair.1 seen hit⟩

end DistributedAlgorithms.AsyncSpanningTree
