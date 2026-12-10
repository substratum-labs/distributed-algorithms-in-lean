import DistributedAlgorithms.IOA.AsyncBroadcastAckOccurrences
import Mathlib.Data.Fintype.Card

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private def RefusalDone (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Prop :=
  (node s (G.source e)).heard (G.reverse e) = true ∧ (node s (G.source e)).refusals e = false

private theorem refusal_done_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) {e : Edge}
    (before : RefusalDone G s e) : RefusalDone G t e := by
  by_cases here : owner G a = G.source e
  · have taken := owner_step move
    rw [here] at taken
    unfold RefusalDone at *
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | stop => rw [taken.2]; exact before
    | respond => rw [taken.2.2.2.2.2.2]; exact before
    | send d m =>
      cases m with
      | search _ => rw [taken.2.2.2.2]; exact before
      | answer response =>
        cases response with
        | childComplete _ => rw [taken.2.2.2.2.2.2.2]; exact before
        | nonChild =>
          rw [taken.2.2.2]
          refine ⟨before.1,?_⟩
          by_cases same : e = d
          · subst e; simp
          · simpa [Function.update_of_ne same] using before.2
    | receive d m =>
      cases m with
      | answer response =>
        rw [taken.2,answerReceived]
        split <;> exact before
      | search payload =>
        rw [taken.2,searchReceived]
        by_cases same : d = G.reverse e
        · subst d
          simp [before.1]
          exact before.2
        · split
          · exact before
          · split
            · simpa [Function.update_of_ne (Ne.symm same)] using before
            · have off : e ≠ G.reverse d := by
                intro eq; apply same; rw [eq,G.reverse_reverse]
              simpa [Function.update_of_ne (Ne.symm same),Function.update_of_ne off] using before
  · unfold RefusalDone
    rw [other_node move here]
    exact before

private theorem refusal_done_persists (run : r.IsExecution (network G root value input)) {e : Edge}
    {j k : Nat} (later : j ≤ k) (done : RefusalDone G (r.stateAt j) e) :
    RefusalDone G (r.stateAt k) e := by
  induction later with
  | refl => exact done
  | @step cut _ prior =>
    cases hit : r.events.get? cut with
    | none => simpa [Path.stateAt,hit] using prior
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact refusal_done_step (run.2 _ _ _ hit) prior

private theorem no_duplicate_kind (run : r.IsExecution (network G root value input))
    {e : Edge} {j k : Nat} {m p : Packet} {s t : Config Node Edge}
    (early : j < k) (first : r.events.get? j = some (.send e m,s))
    (second : r.events.get? k = some (.send e p,t)) : sendKind m ≠ sendKind p := by
  intro same
  have firstStep := owner_step (run.2 _ _ _ first)
  have secondStep := owner_step (run.2 _ _ _ second)
  cases m with
  | search payload =>
    cases p with
    | search other =>
      have before : (node (r.stateAt k) (G.source e)).sent e = true :=
        (sent_search_iff run e k).mpr ⟨j,early,payload,s,first⟩
      have unsent : (node (r.stateAt k) (G.source e)).sent e = false := secondStep.2.2.2.1
      rw [before] at unsent
      contradiction
    | answer response => cases response <;> simp [sendKind] at same
  | answer response =>
    cases response with
    | nonChild =>
      cases p with
      | search _ => simp [sendKind] at same
      | answer outcome =>
        cases outcome with
        | childComplete _ => simp [sendKind] at same
        | nonChild =>
          have pending : (node (r.stateAt j) (G.source e)).refusals e = true := firstStep.2.2.1
          have heard := refusal_has_heard run j (G.source e) e pending
          have after : RefusalDone G (r.stateAt (j+1)) e := by
            rw [Path.poststate first]
            unfold RefusalDone
            have eq : node s (G.source e) =
                {node (r.stateAt j) (G.source e) with
                  refusals := (Function.update (node (r.stateAt j) (G.source e)).refusals e false)} :=
              firstStep.2.2.2
            simp [eq,heard]
          have earlier := (refusal_done_persists run (Nat.succ_le_of_lt early) after).2
          have requested : (node (r.stateAt k) (G.source e)).refusals e = true := secondStep.2.2.1
          rw [earlier] at requested
          contradiction
    | childComplete n =>
      cases p with
      | search _ => simp [sendKind] at same
      | answer outcome =>
        cases outcome with
        | nonChild => simp [sendKind] at same
        | childComplete other =>
          have after : (node (r.stateAt (j+1)) (G.source e)).completed = true := by
            rw [Path.poststate first]
            have eq : node s (G.source e) = {node (r.stateAt j) (G.source e) with completed := true} :=
              firstStep.2.2.2.2.2.2.2
            rw [eq]
          have now := completion_persists run (G.source e) (Nat.succ_le_of_lt early) after
          have unset : (node (r.stateAt k) (G.source e)).completed = false := secondStep.2.2.2.1
          rw [now] at unset
          contradiction

theorem pending_has_earlier_send (run : r.IsExecution (network G root value input)) (k : Nat)
    (e : Edge) (m : Packet) (present : m ∈ queue (r.stateAt k) e) :
    ∃ j < k, ∃ t, r.events.get? j = some (.send e m,t) := by
  induction k with
  | zero =>
    have start : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    rw [start] at present
    contradiction
  | succ k ih =>
    have carry (old : m ∈ queue (r.stateAt k) e) : ∃ j < k+1, ∃ t, r.events.get? j = some (.send e m,t) := by
      obtain ⟨j,earlier,t,hit⟩ := ih old
      exact ⟨j,by omega,t,hit⟩
    cases hit : r.events.get? k with
    | none => exact carry (by simpa [Path.stateAt,hit] using present)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at present
      by_cases relevant : packetEdge a = some e
      · cases a <;> simp only [packetEdge,Option.some.injEq,reduceCtorEq] at relevant
        case send d p =>
          subst d
          rw [queue_sent move,List.mem_append,List.mem_singleton] at present
          rcases present with old | same
          · exact carry old
          · subst p
            exact ⟨k,by omega,t,hit⟩
        case receive d p =>
          subst d
          apply carry
          rw [queue_received move]
          exact List.mem_cons_of_mem _ present
      · rw [queue_unchanged move relevant] at present
        exact carry present

/-- A directed link contains at most one search, one negative answer,
and one aggregate answer in every legal initialized prefix. -/
theorem queue_kinds_nodup (run : r.IsExecution (network G root value input)) (k : Nat) (e : Edge) :
    ((queue (r.stateAt k) e).map sendKind).Nodup := by
  induction k with
  | zero =>
    have start : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [start]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases relevant : packetEdge a = some e
      · cases a <;> simp only [packetEdge,Option.some.injEq,reduceCtorEq] at relevant
        case send d p =>
          subst d
          rw [queue_sent move,List.map_append,List.map_singleton,List.nodup_append]
          refine ⟨ih,by simp,?_⟩
          intro kind member other atNew
          have same : other = sendKind p := List.mem_singleton.mp atNew
          obtain ⟨m,existing,points⟩ := List.mem_map.mp member
          obtain ⟨j,earlier,u,sent⟩ := pending_has_earlier_send run k e m existing
          exact fun eq => no_duplicate_kind run earlier sent hit (points.trans (eq.trans same))
        case receive d p =>
          subst d
          rw [queue_received move] at ih
          exact ih.of_cons
      · rw [queue_unchanged move relevant]
        exact ih

theorem queue_length_le_three (run : r.IsExecution (network G root value input)) (k : Nat) (e : Edge) :
    (queue (r.stateAt k) e).length ≤ 3 := by
  have distinct := queue_kinds_nodup run k e
  have eq := List.toFinset_card_of_nodup distinct
  rw [List.length_map] at eq
  rw [← eq]
  simpa using Finset.card_le_univ ((queue (r.stateAt k) e).map sendKind).toFinset

end DistributedAlgorithms.AsyncBroadcastAck
