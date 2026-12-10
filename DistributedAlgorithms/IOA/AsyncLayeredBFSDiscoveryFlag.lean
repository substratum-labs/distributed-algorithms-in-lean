import DistributedAlgorithms.IOA.AsyncLayeredBFSAllLayers

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def positiveReply (G : Wiring Node Edge) (h : Nat) (s : Local Edge) : Act Node Edge → Bool
  | .receive e (.answer j found) => decide (j = h) && s.waitAnswer (G.reverse e) && found
  | .receive e (.done j found) => decide (j = h) && s.waitDone (G.reverse e) && found
  | _ => false

private theorem finished_not_active {i : Node} {h j : Nat} {s t : Local Edge}
    (close : closeLayer G root i h s t) : t.mode ≠ .active j := by
  unfold closeLayer at close
  split at close
  · split at close <;> subst t <;> simp [finishNotify]
  · obtain ⟨_,_,rfl⟩ := close
    simp [appendOn]

private theorem local_flag_update {i : Node} {s t : Local Edge} {a : Act Node Edge} {h : Nat}
    (move : localStep G root i s a t) (running : s.stopped = false)
    (before : s.mode = .active h) (after : t.mode = .active h) :
    t.found = (s.found || positiveReply G h s a) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    simp [positiveReply]
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    simp [positiveReply]
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    simp [positiveReply]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,ready,_⟩ := move
      rw [before] at ready
      cases ready
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := move
      exact (finished_not_active closes after).elim
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    simp only [receiveFrame,running,Bool.false_eq_true,ite_false]
    cases m <;> simp only [handleFrame,positiveReply]
    case phase j => simp [phaseReceived,before]
    case search j =>
      unfold searchReceived
      split <;> simp [appendOn]
    case answer j found =>
      simp only [answerReceived,before,Mode.active.injEq]
      by_cases matchReply : h = j ∧ s.waitAnswer (G.reverse e) = true
      · obtain ⟨rfl,waited⟩ := matchReply
        simp [waited]
      · rw [ite_eq_right matchReply]
        have noPositive : (decide (j = h) && s.waitAnswer (G.reverse e) && found) = false := by
          by_cases same : j = h
          · subst j
            have notWaiting : s.waitAnswer (G.reverse e) ≠ true := fun wait => matchReply ⟨rfl,wait⟩
            simp [Bool.eq_false_of_not_eq_true notWaiting]
          · simp [same]
        simp [noPositive]
    case done j found =>
      simp only [doneReceived,before,Mode.active.injEq]
      by_cases matchReply : h = j ∧ s.waitDone (G.reverse e) = true
      · obtain ⟨rfl,waited⟩ := matchReply
        simp [waited]
      · rw [ite_eq_right matchReply]
        have noPositive : (decide (j = h) && s.waitDone (G.reverse e) && found) = false := by
          by_cases same : j = h
          · subst j
            have notWaiting : s.waitDone (G.reverse e) ≠ true := fun wait => matchReply ⟨rfl,wait⟩
            simp [Bool.eq_false_of_not_eq_true notWaiting]
          · simp [same]
        simp [noPositive]
    case finished => simp [before]

theorem active_flag_step (run : r.IsExecution (network G root)) (live : NoStops r)
    {k h : Nat} {i : Node} {a : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? k = some (a,t))
    (before : (node (r.stateAt k) i).mode = .active h)
    (after : (node (r.stateAt (k+1)) i).mode = .active h) :
    (node (r.stateAt (k+1)) i).found =
      ((node (r.stateAt k) i).found || (decide (actor G a = i) && positiveReply G h (node (r.stateAt k) i) a)) := by
  have move := run.2 _ _ _ hit
  rw [Path.poststate hit] at after ⊢
  by_cases here : actor G a = i
  · have localMove := actor_step move
    rw [here] at localMove
    simpa [here] using local_flag_update localMove (actual_running run live k i) before after
  · simp [here,other_endpoint move here]

theorem active_found_persists (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {i : Node} (span : a ≤ b)
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    (found : (node (r.stateAt a) i).found = true) :
    (node (r.stateAt b) i).found = true := by
  have throughout (j : Nat) (lo : a ≤ j) (hi : j ≤ b) := active_between run first last lo hi
  clear first last
  induction span with
  | refl => exact found
  | @step k lo ih =>
    have previous := ih (fun j aToJ jToK => throughout j aToJ (jToK.trans (Nat.le_succ _)))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using previous
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := active_flag_step run live hit
        (throughout k lo (Nat.le_succ _))
        (throughout (k+1) (Nat.le_trans lo (Nat.le_succ _)) le_rfl)
      simp [step,previous]

private theorem flag_has_earlier_positive (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {i : Node} (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (reset : (node (r.stateAt a) i).found = false)
    (set : (node (r.stateAt b) i).found = true) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ event t, r.events.get? k = some (event,t) ∧
      positiveReply G h (node (r.stateAt k) i) event = true := by
  induction span with
  | refl => exact False.elim (Bool.noConfusion (reset.symm.trans set))
  | @step k lo ih =>
    cases prior : (node (r.stateAt k) i).found with
    | true =>
      obtain ⟨j,lower,upper,a,t,hit,positive⟩ :=
        ih (fun j lj uj => active j lj (uj.trans (Nat.le_succ k))) prior
      exact ⟨j,lower,upper.trans (Nat.lt_succ_self k),a,t,hit,positive⟩
    | false =>
      cases hit : r.events.get? k with
      | none =>
        have same : (node (r.stateAt k) i).found = true := by simpa [Path.stateAt,hit] using set
        rw [prior] at same
        cases same
      | some event =>
        obtain ⟨a,t⟩ := event
        have step := active_flag_step run live hit
          (active k lo (Nat.le_succ _)) (active (k+1) (Nat.le_trans lo (Nat.le_succ _)) le_rfl)
        rw [set,prior] at step
        have positive := (Bool.and_eq_true_iff.mp step.symm).2
        exact ⟨k,lo,Nat.lt_succ_self _,a,t,hit,positive⟩

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem positive_reply_shape {s : Local Edge} {a : Act Node Edge} {h : Nat}
    (positive : positiveReply G h s a = true) :
    ∃ e kind, a = .receive e (reply kind h true) := by
  cases a <;> simp [positiveReply] at positive
  case receive e frame =>
    cases frame <;> simp at positive
    case answer j found =>
      obtain ⟨⟨rfl,_⟩,rfl⟩ := positive
      exact ⟨e,.search,rfl⟩
    case done j found =>
      obtain ⟨⟨rfl,_⟩,rfl⟩ := positive
      exact ⟨e,.child,rfl⟩

/-- A set flag in an active phase has an actual search discovery as cause.
Following positive child returns strictly decreases the event index. -/
theorem active_found_has_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} {i : Node}
    (active : (node (r.stateAt b) i).mode = .active h)
    (found : (node (r.stateAt b) i).found = true) :
    ∃ j < b, ∃ e t, r.events.get? j = some (.receive e (.search h),t) ∧
      (node (r.stateAt j) (G.target e)).depth = none := by
  induction b using Nat.strong_induction_on generalizing i with
  | ind b ih =>
    obtain ⟨a,earlier,_,_,_,entry,_⟩ := active_has_activation run active
    have first : (node (r.stateAt (a+1)) i).mode = .active h := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    have reset : (node (r.stateAt (a+1)) i).found = false := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    obtain ⟨k,_,before,event,t,hit,positive⟩ :=
      flag_has_earlier_positive run live earlier
        (fun _ lo hi => active_between run first active lo hi) reset found
    obtain ⟨e,kind,rfl⟩ := positive_reply_shape positive
    obtain ⟨j,l,gen,sent,a,u,_,produced,_,origin⟩ := received_reply_origin run kind hit
    have lower := gen.trans (sent.trans before)
    cases kind with
    | search =>
      obtain ⟨rfl,unseen⟩ := origin
      exact ⟨j,lower,G.reverse e,u,produced,(G.target_reverse e).symm ▸ unseen.mp rfl⟩
    | child =>
      obtain ⟨_,active,_,found,_⟩ := origin
      obtain ⟨k,early,e,t,discovery,unseen⟩ := ih j lower active found.symm
      exact ⟨k,early.trans lower,e,t,discovery,unseen⟩

/-- A positive root flag certifies a vertex whose minimum-hop distance is
exactly the new layer. -/
theorem root_flag_certifies_new_layer (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b)
    (found : (node (r.stateAt b) root).found = true) :
    ∃ i, i ∈ frontier G root (h+1) := by
  obtain ⟨j,earlier,e,t,discovery,unseen⟩ := active_found_has_discovery run live closed.1 found
  have depth := received_search_discovery run live discovery
  rw [unseen,← Path.poststate discovery] at depth
  have atClose := depth_persists run earlier depth
  exact ⟨G.target e,((every_root_completion_exact run live closed).1 _ _ |>.mp atClose).2⟩

private theorem tag_completes_once (run : r.IsExecution (network G root))
    {a b h : Nat} {i : Node} (first : CompletedAt r i h a) (second : CompletedAt r i h b) : a = b := by
  have impossible {j k : Nat} (early : j < k)
      (prior : CompletedAt r i h j) (later : CompletedAt r i h k) : False := by
    obtain ⟨active,t,hit⟩ := prior
    obtain ⟨_,_,_,_,_,closes⟩ := actor_step (run.2 _ _ _ hit)
    have keep := active_between run active later.1 (Nat.le_succ j) early
    rw [Path.poststate hit] at keep
    exact finished_not_active closes keep
  rcases lt_trichotomy a b with early | same | later
  · exact (impossible early first second).elim
  · exact same
  · exact (impossible later second first).elim

private theorem retain_positive_until_completion (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b k h : Nat} {i : Node} {event : Act Node Edge} {t : Config Node Edge}
    (first : (node (r.stateAt a) i).mode = .active h)
    (last : (node (r.stateAt b) i).mode = .active h)
    (lo : a ≤ k) (hi : k < b)
    (hit : r.events.get? k = some (event,t)) (here : actor G event = i)
    (positive : positiveReply G h (node (r.stateAt k) i) event = true) :
    (node (r.stateAt b) i).found = true := by
  have prior := active_between run first last lo hi.le
  have next := active_between run first last (lo.trans (Nat.le_succ k)) hi
  have flag := active_flag_step run live hit prior next
  have set : (node (r.stateAt (k+1)) i).found = true := by simp [flag,here,positive]
  exact active_found_persists run live hi next last set

private theorem known_child_flag_reaches_parent (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b j h : Nat} {p c : Node}
    (before : stamp (node (r.stateAt a) p) ≤ h)
    (parentDone : CompletedAt r p h b)
    (child : KnownChild (G := G) (r.stateAt a) h p c)
    (childDone : CompletedAt r c h j)
    (childFound : (node (r.stateAt j) c).found = true) :
    (node (r.stateAt b) p).found = true := by
  obtain ⟨e,depth,source,target,registered,childDepth,inRange⟩ := child
  obtain ⟨_,parentPort⟩ := registered_child_has_parent run live a p e registered
  obtain ⟨_,parentDepth,parentValue,childValue⟩ := actual_parent_depth run a parentPort
  have below : parentDepth < h := by
    rw [target,childDepth] at childValue
    have eq := Option.some.inj childValue
    omega
  obtain ⟨active,t,completion⟩ := parentDone
  obtain ⟨q,early,_,_,_,entry,_⟩ := active_has_activation run active
  have after := phase_entry_after run before entry
  rw [source] at parentValue
  have now := depth_persists run after parentValue
  have interior : (node (r.stateAt q) p).depth ≠ some h := by
    rw [now]
    exact fun eq => below.ne (Option.some.inj eq)
  have still := child_registration_persists run after registered
  have first : (node (r.stateAt (q+1)) p).mode = .active h := by
    rw [entry]
    simp [startLayer,interior]
  have waits : waiting .child (node (r.stateAt (q+1)) p) e = true := by
    rw [entry]
    exact (start_layer_waiting h _ p e).2.mpr ⟨interior,source,still⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ completion)
  obtain ⟨k,lo,hi,found,v,received,waited⟩ :=
    complete_requires_reply_while_waiting run early
      (fun _ lower upper => active_between run first active lower upper) ready .child e source waits
  obtain ⟨g,_,_,_,gen,u,_,produced,_,origin⟩ := received_reply_origin run .child received
  rw [G.source_reverse,target] at origin
  obtain ⟨rfl,phase,_,equals,_⟩ := origin
  have same := tag_completes_once run childDone ⟨phase,u,produced⟩
  subst g
  have yes : found = true := equals.trans childFound
  rw [yes] at received
  refine retain_positive_until_completion run live first active lo hi received ?_ ?_
  · simp [actor,G.target_reverse,source]
  · simpa [positiveReply,reply,G.reverse_reverse,waiting] using waited

private theorem known_tree_flag_reaches_root (run : r.IsExecution (network G root)) (live : NoStops r)
    {a b h : Nat} {i : Node}
    (before : ∀ v, stamp (node (r.stateAt a) v) ≤ h)
    (closed : CompletedAt r root h b)
    (tree : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root i)
    {k : Nat} (done : CompletedAt r i h k) (found : (node (r.stateAt k) i).found = true) :
    (node (r.stateAt b) root).found = true := by
  induction tree generalizing k with
  | refl =>
    have same := tag_completes_once run closed done
    exact same.symm ▸ found
  | @tail p c prior link ih =>
    obtain ⟨j,_,parentDone⟩ := root_completion_covers_known_tree run live before closed prior
    exact ih parentDone (known_child_flag_reaches_parent run live (before p) parentDone link done found)

/-- Each newly discovered minimum-hop layer contributes a positive reply
along the actual tree, so the root cannot close that phase with a clear flag. -/
theorem new_layer_sets_root_flag (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} {i : Node} (closed : CompletedAt r root h b) (new : i ∈ frontier G root (h+1)) :
    (node (r.stateAt b) root).found = true := by
  obtain ⟨a,before,ready⟩ := root_active_has_advance run closed.1
  obtain ⟨exactStart,reciprocal⟩ := every_root_advance_invariant run live ready
  obtain ⟨exactEnd,_⟩ := every_root_completion_exact run live closed
  have depth := (exactEnd i (h+1)).mpr ⟨le_rfl,new⟩
  obtain ⟨e,parent⟩ := positive_depth_has_parent run depth
  obtain ⟨target,g,sourceDepth,targetDepth⟩ := actual_parent_depth run b parent
  have same : g = h := Nat.succ.inj (Option.some.inj (targetDepth.symm.trans depth))
  subst g
  have exactSource := ((exactEnd (G.source e) h).mp sourceDepth).2
  have oldSource := (exactStart (G.source e) h).mpr ⟨le_rfl,exactSource⟩
  have inTree := recorded_in_known_tree run reciprocal oldSource (Nat.le_refl h)
  have global := root_entry_has_no_later_phase run ready
  obtain ⟨k,kBefore,active,t,finish⟩ :=
    root_completion_covers_known_tree run live global closed inTree
  obtain ⟨j,early,_,_,_,entry,_⟩ := active_has_activation run active
  have after := phase_entry_after run (global (G.source e)) entry
  have frontier := depth_persists run after oldSource
  have eligible : searchEligible G (G.source e) (node (r.stateAt j) (G.source e)) e := by
    refine ⟨rfl,?_⟩
    intro omitted
    rw [← G.target_reverse e] at omitted
    obtain ⟨_,g,shallower,sourceValue⟩ := actual_parent_depth run j omitted
    rw [G.source_reverse,target] at shallower
    rw [G.target_reverse,frontier] at sourceValue
    have atEnd := depth_persists run (early.le.trans kBefore) shallower
    have smaller : h = g+1 := Option.some.inj sourceValue
    have same := Option.some.inj (atEnd.symm.trans depth)
    omega
  have parentEdge : (node (r.stateAt b) (G.target e)).parent = some e := by rwa [target]
  obtain ⟨p,_,tag,u,discovered,unseen,tagDepth⟩ := parent_installation_event run parentEdge
  rw [target] at tagDepth
  have eq : tag = h := Nat.succ.inj (Option.some.inj (tagDepth.symm.trans depth))
  subst tag
  obtain ⟨n,lo,hi,v,hit,waited⟩ := frontier_accepts_discovery run early entry frontier finish
    active eligible discovered unseen
  have first : (node (r.stateAt (j+1)) (G.source e)).mode = .active h := by
    rw [entry]
    simp [startLayer,frontier]
  have found : (node (r.stateAt k) (G.source e)).found = true := by
    refine retain_positive_until_completion run live first active lo hi hit ?_ ?_
    · simp [actor,G.target_reverse]
    · simp [positiveReply,G.reverse_reverse,waited]
  exact known_tree_flag_reaches_root run live global closed inTree ⟨active,t,finish⟩ found

theorem root_discovery_flag_exact (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b) :
    (node (r.stateAt b) root).found = true ↔ ∃ i, i ∈ frontier G root (h+1) :=
  ⟨root_flag_certifies_new_layer run live closed,fun ⟨_,new⟩ => new_layer_sets_root_flag run live closed new⟩

/-- Closing a phase into the terminal mode certifies exact shortest hop
distances for every reachable vertex, without a supplied diameter. -/
theorem root_finish_certifies_shortest_hops (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} {t : Config Node Edge}
    (hit : r.events.get? b = some (.internal root .complete,t))
    (active : (node (r.stateAt b) root).mode = .active h)
    (finished : (node t root).mode = .done) :
    ∀ i d, (node (r.stateAt b) i).depth = some d ↔ i ∈ frontier G root d := by
  obtain ⟨_,_,_,j,_,move⟩ := actor_step (run.2 _ _ _ hit)
  change closeLayer G root root j (node (r.stateAt b) root) (node t root) at move
  simp only [closeLayer,ite_true] at move
  have clear : (node (r.stateAt b) root).found ≠ true := by
    intro found
    rw [ite_eq_left found] at move
    rw [move] at finished
    cases finished
  let closed : CompletedAt r root h b := ⟨active,t,hit⟩
  have empty : ¬ ∃ i, i ∈ frontier G root (h+1) := fun discovered =>
    clear ((root_discovery_flag_exact run live closed).mpr discovered)
  have steady : ball G root (h+1) = ball G root h := by
    ext i
    constructor
    · intro member
      by_contra unseen
      obtain ⟨d,bound,witness⟩ := member
      have endLayer : d = h+1 := by
        by_contra wrong
        exact unseen ⟨d,by omega,witness⟩
      subst d
      exact empty ⟨i,witness,fun n shorter walk => unseen ⟨n,Nat.le_of_lt_succ shorter,walk⟩⟩
    · intro old
      exact ball_mono G root old (Nat.le_succ h)
  have exactState := (every_root_completion_exact run live closed).1
  intro i d
  constructor
  · exact fun stored => ((exactState i d).mp stored).2
  · intro shortest
    have known := unchanged_ball_complete G root h steady shortest.1
    obtain ⟨g,bound,witness⟩ := known
    have limited : d ≤ h := (Nat.le_of_not_gt (fun shorter => shortest.2 g shorter witness)).trans bound
    exact (exactState i d).mpr ⟨limited.trans (Nat.le_succ h),shortest⟩

end DistributedAlgorithms.LayeredBFS
