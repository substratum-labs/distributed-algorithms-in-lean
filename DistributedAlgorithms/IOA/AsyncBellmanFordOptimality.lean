import DistributedAlgorithms.IOA.AsyncBellmanFordStability
import DistributedAlgorithms.IOA.AsyncBellmanFordDelivery

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem SimpleCost.endpoint_mem {i : Node} {m : ℝ≥0} {edges visits}
    (path : SimpleCost G w root i m edges visits) : (i,m) ∈ visits := by
  cases path <;> simp

private theorem queued_distance (run : r.IsExecution (network G root w))
    {k : Nat} {e : Edge} {m : ℝ≥0} (waiting : m ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ d ≤ m, (node (r.stateAt k) (G.source e)).distance = some d := by
  obtain ⟨_,_,path,knows⟩ := (states_have_simple_costs run k (G.source e)).2 e m waiting
  exact knows _ _ path.endpoint_mem

variable {time : Nat → ℝ≥0} {delay : ℝ≥0}

private theorem past_deadline (mono : Monotone time) {a b j : Nat} (le : a ≤ b)
    (due : time j ≤ time a+delay) : time j ≤ time b+delay :=
  due.trans (add_le_add_left (mono le) delay)

private theorem queued_neighbor_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    (e : Edge) (k : Nat) {m : ℝ≥0} (waiting : m ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧ time j ≤ time k+delay := by
  obtain ⟨j,t,received,due⟩ := service e k m waiting
  obtain ⟨d,below,present⟩ := local_relaxation G w (owner_step (run.2 _ _ _ received))
    (running run live j (G.target e))
  exact ⟨j+1,d,below,by rwa [Path.poststate received],due⟩

/-- The outgoing relaxation inherits a measured service deadline. When the
outgoing port is the reverse of the incoming advertisement, the earlier
sender's distance already supplies the required estimate. -/
theorem edge_relaxation_within (run : r.IsExecution (network G root w)) (live : NoStops r)
    (mono : Monotone time)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    (e : Edge) (k : Nat) {m : ℝ≥0} (known : (node (r.stateAt k) (G.source e)).distance = some m) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧ time j ≤ time k+delay := by
  induction k generalizing m with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = initial G root (G.source e) := run.1 (.inl (G.source e))
    rw [init] at known
    by_cases rootHere : G.source e = root
    · have zero : 0 = m := Option.some.inj (by simpa only [initial,rootHere,ite_true] using known)
      subst m
      apply queued_neighbor_by run live service e 0
      rw [init]
      simp [initial,rootHere]
    · simp only [initial,rootHere,ite_false] at known
      contradiction
  | succ k ih =>
    have advance : ∀ {m : ℝ≥0}, (node (r.stateAt k) (G.source e)).distance = some m →
        ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d ∧
          time j ≤ time (k+1)+delay := by
      intro m retained
      obtain ⟨j,d,below,present,due⟩ := ih retained
      exact ⟨j,d,below,present,past_deadline mono (Nat.le_succ k) due⟩
    cases hit : r.events.get? k with
    | none => exact advance (by simpa only [Path.stateAt,hit] using known)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at known
      by_cases here : owner G a = G.source e
      · rw [← here] at known
        have localMove := owner_step move
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop i => exact (live k i t hit).elim
        | send d value =>
          obtain ⟨_,_,_,_,post⟩ := localMove
          rw [post] at known
          exact advance (by rw [← here]; exact known)
        | receive d value =>
          have post := localMove.2
          simp only [relax] at post
          split at post
          · have updated : value+w.cost d = m := Option.some.inj (by rw [post] at known; exact known)
            subst m
            by_cases reverse : e = G.reverse d
            · obtain ⟨j,earlier,s,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
                (endpoints G root w) r d run hit
              obtain ⟨_,_,tail,head,_⟩ := owner_step (run.2 _ _ _ sent)
              have wasQueued : value ∈ (node (r.stateAt j) (G.source d)).pending d := by
                change (node (r.stateAt j) (G.source d)).pending d = value::tail at head
                rw [head]
                exact List.mem_cons_self
              obtain ⟨old,below,prior⟩ := queued_distance run wasQueued
              rw [reverse,G.target_reverse]
              exact ⟨j,old,below.trans (le_self_add.trans le_self_add),prior,
                (mono (by omega : j ≤ k+1)).trans le_self_add⟩
            · apply queued_neighbor_by run live service e (k+1)
              rw [Path.poststate hit,← here,post]
              have sourceHere : G.source e = G.target d := here.symm
              simp [sourceHere,owner,reverse]
          · rw [post] at known
            exact advance (by rwa [← here])
      · exact advance (by rwa [other_node move here] at known)

variable [Countable Node] [Countable Edge]

/-- An estimate eventually witnesses the outgoing edge inequality. -/
theorem edge_relaxation (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (e : Edge) (k : Nat) {m : ℝ≥0} (known : (node (r.stateAt k) (G.source e)).distance = some m) :
    ∃ j, ∃ d ≤ m+w.cost e, (node (r.stateAt j) (G.target e)).distance = some d := by
  obtain ⟨j,d,below,present,_⟩ := edge_relaxation_within (time := fun _ => 0) (delay := 0) fair.1 live
    (fun _ _ _ => le_rfl) (fun e k _ waiting => by
      obtain ⟨j,_,t,hit⟩ := pending_eventually_delivered fair live (e := e) (a := k) waiting
      exact ⟨j,t,hit,by simp⟩) e k known
  exact ⟨j,d,below,present⟩

section Finite
variable [Fintype Node] [Fintype Edge]

omit [Fintype Node] [Fintype Edge] in
private theorem stable_edge (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {cut : Nat} (stable : ∀ j ≥ cut, ∀ i,
      (node (r.stateAt j) i).distance = (node (r.stateAt cut) i).distance)
    (e : Edge) {m : ℝ≥0} (source : (node (r.stateAt cut) (G.source e)).distance = some m) :
    ∃ d ≤ m+w.cost e, (node (r.stateAt cut) (G.target e)).distance = some d := by
  obtain ⟨j,d,below,found⟩ := edge_relaxation fair live e cut source
  obtain ⟨later,smaller,present⟩ := distance_persists fair.1 (le_max_right cut j) found
  exact ⟨later,smaller.trans below,(stable _ (le_max_left cut j) _).symm.trans present⟩

omit [Fintype Node] [Fintype Edge] in
private theorem stable_le_walk (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {cut : Nat} (stable : ∀ j ≥ cut, ∀ i,
      (node (r.stateAt j) i).distance = (node (r.stateAt cut) i).distance)
    {i : Node} {c : ℝ≥0} (walk : WalkCost G w root i c) :
    ∃ d ≤ c, (node (r.stateAt cut) i).distance = some d := by
  induction walk with
  | zero => exact ⟨0,le_rfl,root_distance_zero fair.1 cut⟩
  | @extend e m _ ih =>
    obtain ⟨source,smaller,present⟩ := ih
    obtain ⟨target,below,found⟩ := stable_edge fair live stable e present
    exact ⟨target,below.trans (add_le_add_left smaller _),found⟩

/-- In every weakly fair stop-free execution on a finite graph, all reachable
nodes eventually store the minimum cost of a rooted walk. Unreachable nodes
keep their unknown estimate, and later events preserve all these values. -/
theorem fair_converges_to_shortest (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ cut, ∀ j ≥ cut, ∀ i,
      ((node (r.stateAt j) i).distance = none ↔ ¬ ∃ c, WalkCost G w root i c) ∧
      ∀ d, (node (r.stateAt j) i).distance = some d →
        WalkCost G w root i d ∧ ∀ c, WalkCost G w root i c → d ≤ c := by
  obtain ⟨cut,stable⟩ := eventually_stable_distances fair.1
  refine ⟨cut,?_⟩
  intro j later i
  rw [stable j later i]
  constructor
  · constructor
    · rintro missing ⟨c,walk⟩
      obtain ⟨_,_,distance⟩ := stable_le_walk fair live stable walk
      rw [missing] at distance
      contradiction
    · intro unreachable
      cases distance : (node (r.stateAt cut) i).distance with
      | none => rfl
      | some d => exact (unreachable ⟨d,distance_has_walk fair.1 cut i distance⟩).elim
  · intro d distance
    refine ⟨distance_has_walk fair.1 cut i distance,?_⟩
    intro c walk
    obtain ⟨minimum,below,present⟩ := stable_le_walk fair live stable walk
    rw [distance] at present
    exact (Option.some.inj present).symm ▸ below

end Finite
end DistributedAlgorithms.AsyncBellmanFord
