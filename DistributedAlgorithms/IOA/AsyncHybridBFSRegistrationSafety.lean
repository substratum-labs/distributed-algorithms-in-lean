import DistributedAlgorithms.IOA.AsyncHybridBFSRegistration
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.HybridBFS.Registration

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {oldParent : Node → Option Edge} {registered : Edge → Bool}

/-- Evaluate the final flag represented by the receiver, the link FIFO,
and the sender's local FIFO, in that order. -/
def predictedChild (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Bool :=
  (transit s (G.reverse e) ++ (node s (G.target e)).pending (G.reverse e)).foldl
    (fun _ notice => notice) ((node s (G.source e)).children e)

private theorem change_parent_predicts {i : Node} {s : Local Edge} {next : Option Edge} {e : Edge}
    (prior : (wire ++ s.pending (G.reverse e)).foldl (fun _ notice => notice) flag =
      decide (s.parent = some e)) :
    (wire ++ (changeParent G i next s).pending (G.reverse e)).foldl (fun _ notice => notice) flag =
      decide ((changeParent G i next s).parent = some e) := by
  unfold changeParent
  split
  · rename_i allowed
    simp only [G.reverse_reverse]
    by_cases was : s.parent = some e
    · have now : next ≠ some e := fun same => allowed.2 (same.trans was.symm)
      simp [was,now,List.foldl_append]
    · by_cases now : next = some e
      · simp [was,now,List.foldl_append]
      · simpa [was,now] using prior
  · exact prior

private theorem change_parent_keeps_children (i : Node) (s : Local Edge) (next : Option Edge) :
    (changeParent G i next s).children = s.children := by
  unfold changeParent
  split <;> rfl

/-- Each port's registered child flag, after applying its still-pending
notices in FIFO order, agrees with the child's actual parent choice. -/
theorem registration_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G oldParent registered).step s a t)
    (prior : ∀ e, predictedChild G s e = decide ((node s (G.target e)).parent = some e)) :
    ∀ e, predictedChild G t e = decide ((node t (G.target e)).parent = some e) := by
  have action := actor_step move
  intro e
  have old := prior e
  cases a with
  | internal _ x | respond _ x => exact x.elim
  | stop i =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have nodes (j : Node) : node t j = node s j := by
      by_cases here : i = j
      · subst j
        exact post
      · exact other_node move here
    simpa only [predictedChild,nodes,channel_unchanged move (by simp [channelPort])] using old
  | invoke i choice =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have children (j : Node) : (node t j).children = (node s j).children := by
      by_cases here : i = j
      · subst j
        rw [post]
        exact change_parent_keeps_children _ _ _
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [children,channel_unchanged move (by simp [channelPort])]
    by_cases here : i = G.target e
    · subst i
      rw [post]
      exact change_parent_predicts old
    · rw [other_node move here]
      exact old
  | send d m =>
    obtain ⟨_,tail,head,post⟩ := action
    simp only [actor] at head post
    have children (i : Node) : (node t i).children = (node s i).children := by
      by_cases here : G.source d = i
      · subst i
        rw [post]
      · rw [other_node move here]
    have parent (i : Node) : (node t i).parent = (node s i).parent := by
      by_cases here : G.source d = i
      · subst i
        rw [post]
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [children,parent]
    by_cases atPort : d = G.reverse e
    · subst d
      rw [G.source_reverse] at head post
      rw [sent_appends move,post]
      simp only [Function.update_self,List.append_assoc,List.singleton_append]
      rwa [head] at old
    · rw [channel_unchanged move (by simp [channelPort,atPort])]
      by_cases sameNode : G.source d = G.target e
      · rw [← sameNode,post]
        rw [← sameNode] at old
        simpa only [Function.update_of_ne (Ne.symm atPort)] using old
      · rwa [other_node move sameNode]
  | receive d m =>
    obtain ⟨_,post⟩ := action
    simp only [actor] at post
    have pending (i : Node) : (node t i).pending = (node s i).pending := by
      by_cases here : G.target d = i
      · subst i
        rw [post]
        rfl
      · rw [other_node move here]
    have parent (i : Node) : (node t i).parent = (node s i).parent := by
      by_cases here : G.target d = i
      · subst i
        rw [post]
        rfl
      · rw [other_node move here]
    unfold predictedChild at old ⊢
    rw [pending,parent]
    by_cases atPort : d = G.reverse e
    · subst d
      rw [G.target_reverse] at post
      rw [post]
      simp only [receiveFlag,G.reverse_reverse,Function.update_self]
      simpa [received_removes move] using old
    · rw [channel_unchanged move (by simp [channelPort,atPort])]
      by_cases sameNode : G.target d = G.source e
      · rw [← sameNode,post]
        rw [← sameNode] at old
        have off : e ≠ G.reverse d := by
          intro same
          exact atPort (by rw [same,G.reverse_reverse])
        simpa [receiveFlag,Function.update_of_ne off] using old
      · rwa [other_node move sameNode]

variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem registration_at (run : r.IsExecution (network G oldParent registered))
    (initially : ∀ e, registered e = decide (oldParent (G.target e) = some e)) (k : Nat) :
    ∀ e, predictedChild G (r.stateAt k) e = decide ((node (r.stateAt k) (G.target e)).parent = some e) := by
  induction k with
  | zero =>
    intro e
    have start (i : Node) : node (r.stateAt 0) i = initial G oldParent registered i := run.1 (.inl i)
    have empty : transit (r.stateAt 0) (G.reverse e) = [] := run.1 (.inr (G.reverse e))
    simp [predictedChild,start,empty,initial,initially]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact registration_step (run.2 _ _ _ hit) ih

/-- Draining registration traffic makes the physical child flags
reciprocal with the actual local parents, including erased old choices. -/
theorem drained_registrations_are_reciprocal (run : r.IsExecution (network G oldParent registered))
    (initially : ∀ e, registered e = decide (oldParent (G.target e) = some e)) {k : Nat}
    (empty : ∀ e, (node (r.stateAt k) (G.source e)).pending e = [] ∧ transit (r.stateAt k) e = []) :
    ∀ e, (node (r.stateAt k) (G.source e)).children e = true ↔
      (node (r.stateAt k) (G.target e)).parent = some e := by
  intro e
  have reverseEmpty := empty (G.reverse e)
  rw [G.source_reverse] at reverseEmpty
  have prediction := registration_at run initially k e
  simp only [predictedChild,reverseEmpty.1,reverseEmpty.2,List.nil_append,List.foldl_nil] at prediction
  rw [prediction]
  simp

end DistributedAlgorithms.HybridBFS.Registration
