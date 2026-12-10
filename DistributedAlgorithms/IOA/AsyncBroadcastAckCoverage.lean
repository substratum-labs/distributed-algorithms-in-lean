import DistributedAlgorithms.IOA.AsyncBroadcastAckAggregate
import DistributedAlgorithms.IOA.AsyncSpanningTreeSafety
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring ParentPath ParentRel)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

abbrev joined (s : Config Node Edge) (i : Node) : Prop := (node s i).payload.isSome

private theorem joined_persists (run : r.IsExecution (network G root value input))
    {i : Node} {j k : Nat} (later : j ≤ k) (active : joined (r.stateAt j) i) :
    joined (r.stateAt k) i := by
  change (node (r.stateAt k) i).payload.isSome = true
  rwa [(joined_node_stable run later active).2]

private theorem local_new_parent {s t : Local Edge} {a : Act Node Edge} {i : Node}
    (step : localStep G root (input i) i s a t)
    (fresh : s.payload = none) (after : t.payload.isSome) :
    ∃ e m, a = .receive e (.search m) ∧ t.parent = some e ∧ G.target e = i := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2] at after; simp [fresh] at after
  | respond => rw [step.2.2.2.2.2.2] at after; simp [fresh] at after
  | send e m =>
    cases m with
    | search _ => rw [step.2.2.2.2] at after; simp [fresh] at after
    | answer response =>
      cases response with
      | nonChild => rw [step.2.2.2] at after; simp [fresh] at after
      | childComplete _ => rw [step.2.2.2.2.2.2.2] at after; simp [fresh] at after
  | receive e m =>
    cases m with
    | answer response =>
      rw [step.2,answerReceived] at after
      split at after <;> simp [fresh] at after
    | search message =>
      have eq := step.2
      rw [searchReceived] at eq
      split at eq
      · rw [eq] at after
        simp [fresh] at after
      · split at eq
        · refine ⟨e,message,rfl,?_,step.1⟩
          rw [eq]
        · rw [eq] at after
          simp [fresh] at after

/-- A process joins through a real FIFO search and retains a path of
parent edges to the root. Each recorded edge ends at its child. -/
theorem rooted_joined (run : r.IsExecution (network G root value input)) (k : Nat) :
    joined (r.stateAt k) root ∧ (node (r.stateAt k) root).parent = none ∧
    ∀ i, joined (r.stateAt k) i →
      ParentPath G root (fun j => (node (r.stateAt k) j).parent) i ∧
        (∀ e, (node (r.stateAt k) i).parent = some e →
          G.target e = i ∧ joined (r.stateAt k) (G.source e)) := by
  induction k with
  | zero =>
    have start (i) : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    refine ⟨?_,?_,?_⟩
    · unfold joined
      rw [start]
      simp [initial]
    · rw [start]; rfl
    · intro i active
      unfold joined at active
      rw [start] at active
      have same : i = root := by
        by_contra distinct
        simp [initial,distinct] at active
      subst i
      refine ⟨.base,?_⟩
      intro e parent
      rw [start] at parent
      contradiction
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      have after := Path.poststate hit
      have keep {i} (known : joined (r.stateAt k) i) :
          (node t i).parent = (node (r.stateAt k) i).parent ∧ joined t i := by
        obtain ⟨p,m⟩ := joined_node_stable run (Nat.le_succ k) known
        rw [after] at p m
        exact ⟨p,by unfold joined at *; rwa [m]⟩
      have liftPath {i} (path : ParentPath G root (fun j => (node (r.stateAt k) j).parent) i) :
          ParentPath G root (fun j => (node t j).parent) i := by
        induction path with
        | base => exact .base
        | @link child e recorded prior lifted =>
          -- Only reached nodes lie on this path. A parent assignment
          -- itself certifies that its endpoint accepted the broadcast.
          have childJoined : joined (r.stateAt k) child := by
            by_contra unknown
            -- A recorded parent implies a stored payload.
            exact unknown (parent_has_payload run k child e recorded)
          exact .link ((keep childJoined).1.trans recorded) lifted
      rw [after]
      refine ⟨(keep ih.1).2,(keep ih.1).1.trans ih.2.1,?_⟩
      intro i active
      cases before : (node (r.stateAt k) i).payload with
      | some m =>
        have old : joined (r.stateAt k) i := by unfold joined; simp [before]
        obtain ⟨prior,child⟩ := ih.2.2 i old
        refine ⟨liftPath prior,?_⟩
        intro e parent
        rw [(keep old).1] at parent
        obtain ⟨whereAt,source⟩ := child e parent
        exact ⟨whereAt,(keep source).2⟩
      | none =>
        have same : owner G a = i := by
          by_contra different
          unfold joined at active
          rw [other_node move different,before] at active
          contradiction
        subst i
        obtain ⟨e,m,received,parent,target⟩ := local_new_parent (owner_step move) before active
        subst a
        obtain ⟨j,earlier,s,sent,_⟩ :=
          PointToPoint.network_receive_has_earlier_send (endpoints G root value input) r e run hit
        have carries : (node (r.stateAt j) (G.source e)).payload = some m :=
          (owner_step (run.2 _ _ _ sent)).2.2.1
        have oldSource : joined (r.stateAt k) (G.source e) :=
          joined_persists run earlier.le (by unfold joined; simp [carries])
        refine ⟨.link parent (liftPath (ih.2.2 _ oldSource).1),?_⟩
        intro d chosen
        have same := Option.some.inj (chosen.symm.trans parent)
        subst d
        exact ⟨rfl,(keep oldSource).2⟩

theorem parent_wellFounded (run : r.IsExecution (network G root value input)) (k : Nat) :
    WellFounded (ParentRel G (fun j => (node (r.stateAt k) j).parent)) := by
  obtain ⟨_,free,paths⟩ := rooted_joined run k
  have accPath {i} (path : ParentPath G root (fun j => (node (r.stateAt k) j).parent) i) :
      Acc (ParentRel G (fun j => (node (r.stateAt k) j).parent)) i := by
    induction path with
    | base =>
      constructor
      rintro p ⟨e,parent,_⟩
      change (node (r.stateAt k) root).parent = some e at parent
      rw [free] at parent
      contradiction
    | link recorded _ prior =>
      constructor
      rintro p ⟨e,parent,rfl⟩
      have same := Option.some.inj (recorded.symm.trans parent)
      subst e
      exact prior
  constructor
  intro i
  cases parent : (node (r.stateAt k) i).parent with
  | none =>
    constructor
    rintro p ⟨e,atI,_⟩
    change (node (r.stateAt k) i).parent = some e at atI
    rw [parent] at atI
    contradiction
  | some e => exact accPath (paths i (parent_has_payload run k i e parent)).1

def Neighbor (G : Wiring Node Edge) (i j : Node) : Prop :=
  ∃ e, G.source e = i ∧ G.target e = j

theorem root_ready_covers (run : r.IsExecution (network G root value input)) (k : Nat)
    (rootReady : ready G root (node (r.stateAt k) root)) (i : Node)
    (connects : Relation.ReflTransGen (Neighbor G) root i) :
    (node (r.stateAt k) i).payload = some value ∧
      input i ≤ aggregate G (input root) root (node (r.stateAt k) root) := by
  let state := r.stateAt k
  have readied {j} (route : ParentPath G root (fun q => (node state q).parent) j) :
      ready G j (node state j) ∧
        aggregate G (input j) j (node state j) ≤ aggregate G (input root) root (node state root) := by
    induction route with
    | base => exact ⟨rootReady,le_rfl⟩
    | @link j e chosen _ ih =>
      have childJoined := parent_has_payload run k j e chosen
      have target : G.target e = j := ((rooted_joined run k).2.2 j childJoined).2 e chosen |>.1
      have port : e ∈ outgoing G (G.source e) (node state (G.source e)) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,rfl,?_⟩
        intro reverseParent
        cases hp : (node state (G.source e)).parent with
        | none => simp [hp] at reverseParent
        | some p =>
          rw [hp] at reverseParent
          have backwards : G.reverse p = e := Option.some.inj reverseParent
          have fromChild : G.source p = j := by rw [← target,← backwards,G.target_reverse]
          have acyclic := (parent_wellFounded run k).asymmetric
          have first : ParentRel G (fun q => (node state q).parent) (G.source e) j := ⟨e,chosen,rfl⟩
          have second : ParentRel G (fun q => (node state q).parent) j (G.source e) := ⟨p,hp,fromChild⟩
          exact acyclic _ _ first second
      obtain ⟨reply,stored⟩ := Option.isSome_iff_exists.mp (ih.1.2 e port)
      cases reply with
      | nonChild => exact (((stored_nonchild_reply run stored).2.2) (target.symm ▸ chosen)).elim
      | childComplete m =>
        obtain ⟨_,_,earlier,prior,t,hit,readyBefore,_⟩ := stored_child_reply run stored
        have childReady := (ready_result_persists run prior.le readyBefore).1
        have ⟨child,includes⟩ := aggregate_includes_child run port stored
        rw [target] at childReady child
        exact ⟨childReady,child.symm.le.trans (includes.trans ih.2)⟩
  have every (j : Node) (reaches : Relation.ReflTransGen (Neighbor G) root j) :
      joined state j := by
    induction reaches with
    | refl => exact rootReady.1
    | @tail u v _ link previous =>
      obtain ⟨e,src,dst⟩ := link
      subst u
      subst v
      have fromRoot := ((rooted_joined run k).2.2 _ previous).1
      have parentReady := (readied fromRoot).1
      by_cases eligible : (node state (G.source e)).parent.map G.reverse ≠ some e
      · have port : e ∈ outgoing G (G.source e) (node state (G.source e)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,eligible⟩
        have known := ready_search_reached_target run parentReady port
        change (node (r.stateAt k) (G.target e)).payload.isSome = true
        rw [known]
        rfl
      · push Not at eligible
        cases parent : (node state (G.source e)).parent with
        | none => simp [parent] at eligible
        | some p =>
          rw [parent] at eligible
          have eq : G.reverse p = e := Option.some.inj eligible
          rw [← eq,G.target_reverse]
          exact (((rooted_joined run k).2.2 _ previous).2 p parent).2
  obtain ⟨m,present⟩ := Option.isSome_iff_exists.mp (every i connects)
  have known := payload_is_root_value run k i m present
  have atI := (readied ((rooted_joined run k).2.2 i (every i connects)).1).2
  exact ⟨known ▸ present,(le_max_left ..).trans atI⟩

/-- The actual root completion includes every node reachable from the
root. If every node is reachable, its result equals the largest input. -/
theorem root_report_maximum (run : r.IsExecution (network G root value input))
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i)
    {k result : Nat} {t : Config Node Edge} (hit : r.events.get? k = some (.respond root result,t)) :
    (∀ i, (node (r.stateAt k) i).payload = some value ∧ input i ≤ result) ∧
      ∃ i, result = input i := by
  have facts := owner_step (run.2 _ _ _ hit)
  have atRoot : ready G root (node (r.stateAt k) root) := facts.2.2.2.2.1
  have resultEq : result = aggregate G (input root) root (node (r.stateAt k) root) := facts.2.2.2.2.2.1
  exact ⟨fun i => by rw [resultEq]; exact root_ready_covers run k atRoot i (connected i),
    aggregate_has_origin run k _ _ _ hit rfl⟩

end DistributedAlgorithms.AsyncBroadcastAck
