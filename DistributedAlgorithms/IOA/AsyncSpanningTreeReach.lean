import DistributedAlgorithms.IOA.AsyncSpanningTreeSafety

namespace DistributedAlgorithms.AsyncSpanningTree

open IOA
variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

theorem never_stopped (run : r.IsExecution (network G root)) (live : NoStops r) (k : Nat) (i : Node) :
    (node (r.stateAt k) i).stopped = false := by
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
      rw [Path.poststate hit]
      have move := run.2 _ _ _ hit
      by_cases same : owner G a = i
      · subst i
        have taken := owner_step move
        cases a <;> simp only [owner,localStep] at taken prior ⊢
        case invoke _ x => exact x.elim
        case internal _ x => exact x.elim
        case stop j => exact (live k j t hit).elim
        case send => rw [taken.2.2.2.2.2]; exact prior
        case respond => rw [taken.2.2.2.2.2]; exact prior
        case receive =>
          rw [taken.2,takeSearch]
          split <;> exact prior
      · rw [other_node move same]
        exact prior

theorem discovered_persists (run : r.IsExecution (network G root)) {i : Node} {j k : Nat}
    (later : j ≤ k) (active : discovered root i (node (r.stateAt j) i)) :
    discovered root i (node (r.stateAt k) i) := by
  rcases active with base | found
  · exact Or.inl base
  · obtain ⟨e,before⟩ := Option.isSome_iff_exists.mp found
    exact Or.inr (Option.isSome_iff_exists.mpr ⟨e,parent_persists run later before⟩)

theorem sent_effect {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) (e : Edge) :
    (node t (G.source e)).sent e =
      (match a with
      | .send d _ => if d = e then true else (node s (G.source e)).sent e
      | _ => (node s (G.source e)).sent e) := by
  by_cases same : owner G a = G.source e
  · have taken := owner_step move
    rw [same] at taken
    cases a <;> simp only [localStep] at taken ⊢
    case invoke _ x => exact x.elim
    case internal _ x => exact x.elim
    case stop => rw [taken.2]
    case respond => rw [taken.2.2.2.2.2]
    case receive =>
      rw [taken.2,takeSearch]
      split <;> rfl
    case send d _ =>
      rw [taken.2.2.2.2.2]
      by_cases sameEdge : d = e
      · subst d
        simp
      · simp [Function.update_of_ne (Ne.symm sameEdge),sameEdge]
  · rw [other_node move same]
    cases a <;> simp only
    case send d _ =>
      have different : d ≠ e := fun eq => same (congrArg G.source eq)
      simp [different]

private theorem no_send_flag (run : r.IsExecution (network G root)) (e : Edge)
    (unsent : ∀ j t, r.events.get? j ≠ some (.send e (),t)) (k : Nat) :
    (node (r.stateAt k) (G.source e)).sent e = false := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) (G.source e) = initial := run.1 (.inl (G.source e))
    rw [start]
    rfl
  | succ k prior =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,sent_effect (run.2 _ _ _ hit)]
      cases a <;> simp only
      case send d packet =>
        cases packet
        have other : d ≠ e := by
          intro eq
          subst d
          exact unsent k t hit
        simpa [other] using prior
      all_goals exact prior

variable [Countable Node] [Countable Edge]

/-- A search crosses an outgoing link under fairness unless its target
was already discovered. The omitted reverse-parent link enters an
already discovered process by the causal parent invariant. -/
theorem discovered_across_edge (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (e : Edge) {cut : Nat} (active : discovered root (G.source e) (node (r.stateAt cut) (G.source e))) :
    ∃ j, discovered root (G.target e) (node (r.stateAt j) (G.target e)) := by
  classical
  by_contra! never
  have anyDelivery {k t} (hit : r.events.get? k = some (.receive e (),t)) : False := by
    have unmarked := never k
    have nonRoot : G.target e ≠ root := fun atRoot => unmarked (Or.inl atRoot)
    have fresh : (node (r.stateAt k) (G.target e)).parent = none := by
      cases hp : (node (r.stateAt k) (G.target e)).parent with
      | none => rfl
      | some par => exact (unmarked (Or.inr (Option.isSome_iff_exists.mpr ⟨par,hp⟩))).elim
    have taken := owner_step (fair.1.2 _ _ _ hit)
    have parent := first_search_parent G root taken (never_stopped fair.1 live k _) nonRoot fresh
    apply never (k+1)
    rw [Path.poststate hit]
    exact Or.inr (Option.isSome_iff_exists.mpr ⟨e,parent⟩)
  have unsent (k t) (hit : r.events.get? k = some (.send e (),t)) : False := by
    obtain ⟨j,_,x,delivery,_⟩ := PointToPoint.network_send_eventually_received
      (endpoints G root) (processTasks G root) r e fair hit
    exact anyDelivery delivery
  let i := G.source e
  let job : (processTasks G root i).Task := .inl ⟨e,rfl⟩
  let task : (tasks G root).Task := ⟨.inl i,job⟩
  have enabled (j : Nat) (later : cut ≤ j) : (tasks G root).Enabled task (r.stateAt j) := by
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
      (PointToPoint.localTasks (endpoints G root) (processTasks G root)) (r.stateAt j)
      (.inl i) job).mpr
    have safe (pe : Edge) (parent : pe ∈ (node (r.stateAt j) i).parent) : e ≠ G.reverse pe := by
      intro reversed
      have parentActive := parent_is_discovered fair.1 (Option.mem_def.mp parent)
      have target : G.target e = G.source pe := by rw [reversed,G.target_reverse]
      exact never j (target.symm ▸ parentActive)
    exact ⟨.send e (), {node (r.stateAt j) i with sent := (Function.update (node (r.stateAt j) i).sent e true)},
      ⟨⟨e,rfl⟩,rfl,rfl⟩,rfl,never_stopped fair.1 live j i,discovered_persists fair.1 later active,
      no_send_flag fair.1 e unsent j,safe,rfl⟩
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,_,a,t,hit,member⟩ := occurs cut
    cases a with
    | send d packet =>
      obtain ⟨port,portEq,edgeEq⟩ := member
      have exactPort : port = ⟨e,rfl⟩ := Sum.inl.inj portEq.symm
      subst port
      have exactEdge : d = e := edgeEq
      subst d
      cases packet
      exact unsent j t hit
    | respond j parent =>
      have impossible : job = Sum.inr parent := member.1
      contradiction
    | receive | stop | internal | invoke => exact member.elim
  · obtain ⟨j,later,off⟩ := disabled cut
    exact off (enabled j later)

def Neighbor (G : Wiring Node Edge) (i j : Node) : Prop :=
  ∃ e, G.source e = i ∧ G.target e = j

theorem connected_discovered (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (i : Node) (reaches : Relation.ReflTransGen (Neighbor G) root i) :
    ∃ k, discovered root i (node (r.stateAt k) i) := by
  induction reaches with
  | refl => exact ⟨0,Or.inl rfl⟩
  | tail _ link ih =>
    obtain ⟨k,active⟩ := ih
    obtain ⟨e,source,target⟩ := link
    simpa [target] using discovered_across_edge fair live e (source.symm ▸ active)

end DistributedAlgorithms.AsyncSpanningTree
