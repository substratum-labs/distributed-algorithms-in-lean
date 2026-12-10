import DistributedAlgorithms.IOA.AsyncLayeredBFSProbeBudget

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem matching_positive_registers (run : r.IsExecution (network G root)) (live : NoStops r)
    {k h : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive (G.reverse e) (.answer h true),t))
    (active : (node (r.stateAt k) (G.source e)).mode = .active h)
    (waited : (node (r.stateAt k) (G.source e)).waitAnswer e = true) :
    (node (r.stateAt (k+1)) (G.source e)).children e = true := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor,G.target_reverse] at post
  rw [Path.poststate hit,post]
  simp [receiveFrame,actual_running run live k (G.source e),handleFrame,answerReceived,
    G.reverse_reverse,active,waited]

/-- Any frontier search that actually installed its target cannot be
answered by a negative reply on the same phase and port. The completion
certifies that the matching positive reply was accepted. -/
theorem frontier_accepts_discovery (run : r.IsExecution (network G root))
    {a b j h : Nat} {i : Node} {e : Edge} {s : Local Edge} {t u : Config Node Edge}
    (span : a ≤ b) (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    (eligible : searchEligible G i s e)
    (discover : r.events.get? j = some (.receive e (.search h),u))
    (unseen : (node (r.stateAt j) (G.target e)).depth = none) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ v,
      r.events.get? k = some (.receive (G.reverse e) (.answer h true),v) ∧
      (node (r.stateAt k) i).waitAnswer e = true := by
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began]; simp [startLayer,frontier]
  have waits : waiting .search (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).1.mpr ⟨frontier,eligible⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨k,lo,hi,found,v,replyHit,wasWaiting⟩ :=
    complete_requires_reply_while_waiting run span
      (fun _ lower upper => active_between run first last lower upper) ready .search e eligible.1 waits
  obtain ⟨p,_,_,_,action,q,_,originHit,_,origin⟩ := received_reply_origin run .search replyHit
  have reason : action = .receive e (.search h) ∧
      (found = true ↔ (node (r.stateAt p) (G.target e)).depth = none) := by
    simpa [ReplyOrigin,G.reverse_reverse,G.source_reverse] using origin
  have other : r.events.get? p = some (.receive e (probe .search h),q) := reason.1 ▸ originHit
  have same := probe_receive_unique run .search discover other
  subst p
  have positive := reason.2.mpr unseen
  subst found
  exact ⟨k,lo,hi,v,replyHit,wasWaiting⟩

/-- The matched positive reply installs the child flag before closure. -/
theorem frontier_registers_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b j h : Nat} {i : Node} {e : Edge} {s : Local Edge} {t u : Config Node Edge}
    (span : a ≤ b) (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    (eligible : searchEligible G i s e)
    (discover : r.events.get? j = some (.receive e (.search h),u))
    (unseen : (node (r.stateAt j) (G.target e)).depth = none) :
    (node (r.stateAt b) i).children e = true := by
  obtain ⟨k,lo,hi,v,hit,wasWaiting⟩ :=
    frontier_accepts_discovery run span began frontier closed last eligible discover unseen
  have first : (node (r.stateAt a) i).mode = .active h := by rw [began]; simp [startLayer,frontier]
  have localActive : (node (r.stateAt k) (G.source e)).mode = .active h := by
    rw [eligible.1]
    exact active_between run first last lo hi.le
  have waited : (node (r.stateAt k) (G.source e)).waitAnswer e = true := by
    rw [eligible.1]
    exact wasWaiting
  rw [← eligible.1]
  exact child_registration_persists run hi (matching_positive_registers run live hit localActive waited)

/-- A known depth prevents all subsequent changes to the accompanying parent. -/
theorem known_parent_constant (run : r.IsExecution (network G root)) {a b : Nat} (span : a ≤ b)
    {i : Node} {g : Nat} (known : (node (r.stateAt a) i).depth = some g) :
    (node (r.stateAt b) i).parent = (node (r.stateAt a) i).parent := by
  induction span with
  | refl => rfl
  | @step k later ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step move) with unchanged | ⟨_,_,_,_,unknown,_,_⟩
        · exact (congrArg Prod.snd unchanged).trans ih
        · have before := depth_persists run later known
          rw [unknown] at before
          contradiction
      · rwa [other_endpoint move here]

/-- The edge installed as a parent came from a search that was delivered to
an undiscovered target. Its tag is one less than the recorded depth. -/
theorem parent_installation_event (run : r.IsExecution (network G root)) {k : Nat} {e : Edge}
    (parent : (node (r.stateAt k) (G.target e)).parent = some e) :
    ∃ j < k, ∃ h t, r.events.get? j = some (.receive e (.search h),t) ∧
      (node (r.stateAt j) (G.target e)).depth = none ∧
      (node (r.stateAt k) (G.target e)).depth = some (h+1) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) (G.target e) = start root (G.target e) := run.1 (.inl (G.target e))
    simp [init,start] at parent
  | succ k ih =>
    have earlier (was : (node (r.stateAt k) (G.target e)).parent = some e) :
        ∃ j < k+1, ∃ h t, r.events.get? j = some (.receive e (.search h),t) ∧
          (node (r.stateAt j) (G.target e)).depth = none ∧
          (node (r.stateAt (k+1)) (G.target e)).depth = some (h+1) := by
      obtain ⟨j,before,h,t,hit,unseen,depth⟩ := ih was
      exact ⟨j,before.trans (Nat.lt_succ_self _),h,t,hit,unseen,depth_persists run (Nat.le_succ _) depth⟩
    cases hit : r.events.get? k with
    | none => exact earlier (by simpa [Path.stateAt,hit] using parent)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      have post := Path.poststate hit
      rw [post] at parent
      by_cases here : actor G a = G.target e
      · have localMove := actor_step move
        rw [here] at localMove
        rcases local_memory_change localMove with old | ⟨d,h,rfl,_,unseen,depth,installed⟩
        · exact earlier ((congrArg Prod.snd old).symm.trans parent)
        · have same : d = e := Option.some.inj (installed.symm.trans parent)
          subst d
          exact ⟨k,Nat.lt_succ_self _,h,t,hit,unseen,post.symm ▸ depth⟩
      · exact earlier (by rwa [other_endpoint move here] at parent)

end DistributedAlgorithms.LayeredBFS
