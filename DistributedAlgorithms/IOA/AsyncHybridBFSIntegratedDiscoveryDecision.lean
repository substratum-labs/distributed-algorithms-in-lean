import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscoveryOrigin
import DistributedAlgorithms.IOA.AsyncHybridBFSBlockProgress

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)
open LayeredBFS (ball frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def searchReceive : Act Node Edge → Bool
  | .receive _ (.work (.search _)) => true
  | _ => false

omit [DecidableEq Edge] in
private theorem activate_keeps_distance (i : Node) (s : LocalState Edge) :
    (activate G b old i s).search.work.distance = s.search.work.distance := by
  unfold activate
  split
  · rfl
  · simp only [DelayedSeed.activate,DelayedSeed.project]
    split <;> rfl

private theorem local_update_distance {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (step : localStep G root b old parents i s a t) :
    t.search.work.distance = s.search.work.distance ∨
      searchReceive a = true ∧ t.search.work.distance.isSome = true := by
  cases a with
  | invoke _ x => exact x.elim
  | stop => obtain ⟨_,rfl⟩ := step; exact Or.inl rfl
  | respond _ result =>
    cases result
    obtain ⟨_,_,_,_,_,_,rfl⟩ := step
    exact Or.inl rfl
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := step
      exact Or.inl (activate_keeps_distance i s)
    | release => obtain ⟨_,_,_,_,_,_,rfl⟩ := step; exact Or.inl rfl
  | send e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_,_,_,rfl⟩ := step; exact Or.inl rfl
    | work job => cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := step <;> exact Or.inl rfl
  | receive e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_,rfl⟩ := step; exact Or.inl rfl
    | work job =>
      obtain ⟨_,rfl⟩ := step
      have result (x : LocalState Edge) :
          (engageOrAck G root i e x).search.work.distance = x.search.work.distance := by
        unfold engageOrAck
        split <;> rfl
      unfold receiveWork
      split
      · exact Or.inl rfl
      · rw [result]
        cases job with
        | register => exact Or.inl rfl
        | wake tag =>
          change (if tag = b.base ∧ parents i = some e then activate G b old i s else s).search.work.distance =
            s.search.work.distance ∨ _
          left
          split
          · exact activate_keeps_distance i s
          · rfl
        | search payload =>
          change (receive G i b e payload s.search.work).distance = s.search.work.distance ∨
            true = true ∧ (receive G i b e payload s.search.work).distance.isSome = true
          by_cases accepted : payload.base = b.base ∧ b.base < payload.distance+1 ∧
              payload.distance+1 ≤ b.limit ∧ Better (payload.distance+1) s.search.work.distance
          · exact Or.inr ⟨rfl,by simp [receive,accepted]⟩
          · exact Or.inl (by simp [receive,accepted])

private theorem step_changes_distance {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) (i : Node) :
    (node t i).search.work.distance = (node s i).search.work.distance ∨
      (actor G a = i ∧ searchReceive a = true ∧ (node t i).search.work.distance.isSome = true) := by
  by_cases here : actor G a = i
  · subst i
    exact (local_update_distance (actor_step move)).imp_right (fun h => ⟨rfl,h⟩)
  · exact Or.inl (by rw [other_endpoint move here])

private theorem step_first_discovery {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) {i : Node}
    (before : (node s i).search.work.distance = none)
    (after : (node t i).search.work.distance.isSome = true) :
    DiscoveringSearch G s t a := by
  rcases step_changes_distance move i with same | ⟨here,search,_⟩
  · rw [same,before] at after
    contradiction
  · cases a with
    | invoke _ x => exact x.elim
    | internal | stop | respond | send => contradiction
    | receive port frame =>
      cases frame with
      | acknowledgment => contradiction
      | work job =>
        cases job with
        | wake | register => contradiction
        | search payload =>
          change G.target port = i at here
          subst i
          exact ⟨before,after⟩

theorem unknown_at_start_known_at_cut (run : r.IsExecution (network G root b old parents))
    (n : Nat) {i : Node} (absent : old i = none)
    (discovered : (node (r.stateAt n) i).search.work.distance.isSome = true) :
    ∃ k < n, ∃ a post, r.events.get? k = some (a,post) ∧
      DiscoveringSearch G (r.stateAt k) post a := by
  induction n with
  | zero =>
    have initial : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    rw [initial] at discovered
    simp [makeInitial,absent] at discovered
  | succ n ih =>
    cases prior : (node (r.stateAt n) i).search.work.distance with
    | some depth =>
      obtain ⟨j,earlier,a,post,hit,found⟩ := ih (by simp [prior])
      exact ⟨j,by omega,a,post,hit,found⟩
    | none =>
      cases hit : r.events.get? n with
      | none => simp [Path.stateAt,hit,prior] at discovered
      | some event =>
        obtain ⟨a,post⟩ := event
        rw [Path.poststate hit] at discovered
        exact ⟨n,Nat.lt_succ_self n,a,post,hit,step_first_discovery (run.2 _ _ _ hit) prior discovered⟩

theorem known_persists_after_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) {i : Node}
    (known : (node s i).search.work.distance.isSome = true) :
    (node t i).search.work.distance.isSome = true := by
  rcases step_changes_distance move i with same | ⟨_,_,knownNext⟩
  · rwa [same]
  · exact knownNext

private theorem known_persists (run : r.IsExecution (network G root b old parents))
    {i : Node} {m n : Nat} (later : m ≤ n)
    (known : (node (r.stateAt m) i).search.work.distance.isSome = true) :
    (node (r.stateAt n) i).search.work.distance.isSome = true := by
  induction n, later using Nat.le_induction with
  | base => exact known
  | succ n _ ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact known_persists_after_step (run.2 _ _ _ hit) ih

theorem root_flag_iff_next_layer (run : r.IsExecution (network G root b old parents))
    (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {t : Config Node Edge} (report : r.events.get? n = some (.respond root (),t)) :
    (discoveryAt G r n).seen root = true ↔
      ∃ i d, b.base < d ∧ d ≤ b.limit ∧ i ∈ frontier G root d := by
  have exactDepths := (actual_report_exact_with_parents run live oldExact oldParents report).2.1
  constructor
  · intro flagged
    obtain ⟨k,before,a,post,hit,first⟩ := set_flag_has_actual_discovery flagged
    have firstAt : ∃ i, (node (r.stateAt k) i).search.work.distance = none ∧
        (node post i).search.work.distance.isSome = true := by
      cases a with
      | invoke _ x => exact x.elim
      | stop | internal | respond | send => exact first.elim
      | receive port frame =>
        cases frame with
        | acknowledgment => exact first.elim
        | work job =>
          cases job with
          | wake | register => exact first.elim
          | search payload => exact ⟨G.target port,first⟩
    obtain ⟨i,unknown,discovered⟩ := firstAt
    have absent : old i = none := by
      cases label : old i with
      | none => rfl
      | some d =>
        have initial : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
        have existed := known_persists run (Nat.zero_le k) (i := i) (by simp [initial,makeInitial,label])
        simp [unknown] at existed
    have atReport := known_persists run (Nat.succ_le_of_lt before) (i := i) (by simpa [Path.poststate hit] using discovered)
    obtain ⟨d,label⟩ := Option.isSome_iff_exists.mp atReport
    obtain ⟨inside,layer⟩ := (exactDepths i d).mp label
    have beyond : b.base < d := Nat.lt_of_not_ge fun fit => by
      have impossible := (oldExact i d).mpr ⟨fit,layer⟩
      rw [absent] at impossible
      contradiction
    exact ⟨i,d,beyond,inside,layer⟩
  · rintro ⟨i,d,beyond,inside,layer⟩
    have absent : old i = none := by
      cases label : old i with
      | none => rfl
      | some j =>
        obtain ⟨within,prior⟩ := (oldExact i j).mp label
        exact (layer.2 j (within.trans_lt beyond) prior.1).elim
    have atReport := (exactDepths i d).mpr ⟨inside,layer⟩
    exact prior_discovery_sets_root_flag run live report
      (unknown_at_start_known_at_cut run n absent (by simp [atReport]))

/-- A positive-width block's false report bit certifies that no reachable
vertex is missing. The decision uses only the root's latched bit. -/
theorem false_root_flag_covers_component (run : r.IsExecution (network G root b old parents))
    (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents) (positive : 0 < b.width)
    {n : Nat} {t : Config Node Edge} (report : r.events.get? n = some (.respond root (),t))
    (noGrowth : (discoveryAt G r n).seen root = false) :
    ∀ i k, HopWalk G root i k → i ∈ ball G root b.base := by
  apply no_growth_covers_component positive
  intro i d beyond inside layer
  have flagged := (root_flag_iff_next_layer run live oldExact oldParents report).mpr
    ⟨i,d,beyond,inside,layer⟩
  rw [noGrowth] at flagged
  contradiction


end DistributedAlgorithms.HybridBFS.Integrated

