import DistributedAlgorithms.IOA.AsyncHybridBFSControlCreditSteps
import DistributedAlgorithms.IOA.AsyncHybridBFSControlOwnership

namespace DistributedAlgorithms.HybridBFS.Control

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem begin_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root b old parents).step s (.internal i .begin) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,_,_,post⟩ := actor_step move
  simp only [actor] at post
  have same (j : Node) : (node t j).engagedVia = (node s j).engagedVia ∧
      (node t j).outstanding = (node s j).outstanding ∧ (node t j).acks = (node s j).acks := by
    by_cases here : i = j
    · subst j
      rw [post]
      exact ⟨(activate_credit_fields (G := G) (b := b) (old := old) (parents := parents) i _).1,
        (activate_credit_fields (G := G) (b := b) (old := old) (parents := parents) i _).2.1,
        (activate_credit_fields (G := G) (b := b) (old := old) (parents := parents) i _).2.2.1⟩
    · rw [other_endpoint move here]
      exact ⟨rfl,rfl,rfl⟩
  have wire (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  unfold credit
  rw [(same (G.source e)).2.1,(same (G.target e)).1,(same (G.target e)).2.2,wire,wire]
  exact exactBefore e

/-- Wake and search both use the same accounting. At every live boundary
each unit of outstanding work is represented in exactly one of the
physical, withheld, pending acknowledgment, or returning locations. -/
theorem actual_exact_credit {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat) :
    ∀ e, (node (r.stateAt n) (G.source e)).outstanding e = credit G (r.stateAt n) e := by
  induction n with
  | zero => exact (initial_credit _ run.1).balanced
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | stop i => exact (live n i t hit).elim
      | invoke _ x => exact x.elim
      | respond i x => cases x; exact report_credit move ih
      | internal i cmd =>
        cases cmd with
        | begin => exact begin_credit move ih
        | release => exact disengage_credit move (actual_parent_target run n) ih
      | send d frame =>
        cases frame with
        | work job => exact work_send_credit move ih
        | acknowledgment => exact ack_send_credit move ih
      | receive d frame =>
        cases frame with
        | work job => exact work_receive_credit move (actual_running run live n _) ih
        | acknowledgment => exact ack_receive_credit move ih

end DistributedAlgorithms.HybridBFS.Control
