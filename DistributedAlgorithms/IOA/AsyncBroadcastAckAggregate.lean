import DistributedAlgorithms.IOA.AsyncBroadcastAckSafety
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem aggregate_source (i : Node) (s : Local Edge) :
    aggregate G (input i) i s = input i ∨
      ∃ e ∈ outgoing G i s, s.replies e = some (.childComplete (aggregate G (input i) i s)) := by
  let ceiling := (outgoing G i s).sup (fun e => childValue (s.replies e))
  by_cases keeps : ceiling ≤ input i
  · exact Or.inl (max_eq_left keeps)
  · have greater : input i < ceiling := Nat.lt_of_not_ge keeps
    have hasEdge : (outgoing G i s).Nonempty := by
      by_contra empty
      have noEdge := Finset.not_nonempty_iff_eq_empty.mp empty
      have zero : ceiling = 0 := by simp [ceiling,noEdge]
      omega
    obtain ⟨e,member,equal⟩ :=
      (outgoing G i s).exists_mem_eq_sup hasEdge (fun e => childValue (s.replies e))
    have maxEq : aggregate G (input i) i s = ceiling := max_eq_right greater.le
    have positive : 0 < childValue (s.replies e) := by
      change ceiling = childValue (s.replies e) at equal
      rw [← equal]
      omega
    refine Or.inr ⟨e,member,?_⟩
    cases reply : s.replies e with
    | none => simp [reply,childValue] at positive
    | some response =>
      cases response with
      | nonChild => simp [reply,childValue] at positive
      | childComplete m =>
        change ceiling = childValue (s.replies e) at equal
        rw [reply] at equal
        rw [maxEq,equal]
        rfl

def reportedValue : Act Node Edge → Option Nat
  | .send _ (.answer (.childComplete result)) | .respond _ result => some result
  | _ => none

private theorem report_evaluates {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root value input).step s a t) {result : Nat}
    (emitted : reportedValue a = some result) :
    result = aggregate G (input (owner G a)) (owner G a) (node s (owner G a)) := by
  cases a with
  | respond i data =>
    have same : data = result := Option.some.inj emitted
    subst data
    exact (owner_step step).2.2.2.2.2.1
  | send e m =>
    cases m with
    | search _ => contradiction
    | answer reply =>
      cases reply with
      | nonChild => contradiction
      | childComplete data =>
        have same : data = result := Option.some.inj emitted
        subst data
        exact (owner_step step).2.2.2.2.2.2.1
  | receive | stop | internal | invoke => contradiction

/-- Every positive reply and root completion carries an original input.
A child value is traced through a stored receipt to a strictly earlier
send; the proof never assumes that the root has already covered the tree. -/
theorem aggregate_has_origin (run : r.IsExecution (network G root value input)) (k : Nat) :
    ∀ act t result, r.events.get? k = some (act,t) → reportedValue act = some result →
      ∃ i, result = input i := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro act t result hit emits
    have equal := report_evaluates (run.2 _ _ _ hit) emits
    let i := owner G act
    rcases aggregate_source i (node (r.stateAt k) i) with mine | ⟨e,_,fromChild⟩
    · exact ⟨i,equal.trans mine⟩
    · have stored : (node (r.stateAt k) i).replies e = some (.childComplete result) := by
        rwa [equal]
      obtain ⟨j,earlier,q,receipt,_⟩ := stored_reply_has_receive run k i e stored
      obtain ⟨p,prior,s,sent,_⟩ := child_reply_provenance run receipt
      exact ih p (Nat.lt_trans prior earlier) _ _ result sent rfl

/-- A completed child contributes the same aggregate at all later
boundaries. The parent's aggregate is at least that stored value. -/
theorem aggregate_includes_child (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge} {child : Nat}
    (port : e ∈ outgoing G i (node (r.stateAt k) i))
    (stored : (node (r.stateAt k) i).replies e = some (.childComplete child)) :
    child = aggregate G (input (G.target e)) (G.target e) (node (r.stateAt k) (G.target e)) ∧
      child ≤ aggregate G (input i) i (node (r.stateAt k) i) := by
  obtain ⟨_,_,j,early,t,hit,wasReady,reported⟩ := stored_child_reply run stored
  have stays := (ready_result_persists run early.le wasReady).2
  refine ⟨reported.trans stays.symm,?_⟩
  unfold aggregate
  apply le_trans _ (le_max_right ..)
  have sup := Finset.le_sup (f := fun d => childValue ((node (r.stateAt k) i).replies d)) port
  rw [stored] at sup
  exact sup

theorem ready_search_reached_target (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge} (done : ready G i (node (r.stateAt k) i))
    (port : e ∈ outgoing G i (node (r.stateAt k) i)) :
    (node (r.stateAt k) (G.target e)).payload = some value := by
  obtain ⟨reply,stored⟩ := Option.isSome_iff_exists.mp (done.2 e port)
  cases reply with
  | nonChild => exact (stored_nonchild_reply run stored).2.1
  | childComplete child =>
    obtain ⟨_,_,j,early,t,hit,wasReady,_⟩ := stored_child_reply run stored
    have state := joined_node_stable run early.le wasReady.1
    obtain ⟨received,atChild⟩ := Option.isSome_iff_exists.mp wasReady.1
    have eq := payload_is_root_value run j (G.target e) received atChild
    exact state.2.trans (by rwa [eq] at atChild)

end DistributedAlgorithms.AsyncBroadcastAck
