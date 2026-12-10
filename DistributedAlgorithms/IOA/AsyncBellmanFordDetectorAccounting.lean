import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorCreditSteps

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

private theorem local_stopped_unchanged {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root w i s a t) (notStop : ∀ j, a ≠ .stop j) :
    t.work.stopped = s.work.stopped := by
  cases a with
  | stop j => exact (notStop j rfl).elim
  | invoke _ x => exact x.elim
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,eq⟩ := move
    rw [eq]
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,parent,_,eq⟩ := move
    simp only [eq,returnToParent]
  | send e frame =>
    cases frame with
    | work m =>
      obtain ⟨_,_,_,tail,_,eq⟩ := move
      rw [eq]
    | acknowledgment =>
      obtain ⟨_,_,_,eq⟩ := move
      simp only [eq,ackSent]
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,eq⟩ := move
      simp only [eq,ackReceived]
    | work m =>
      obtain ⟨_,eq⟩ := move
      rw [eq,workReceived]
      split
      · rfl
      · simp only [AsyncBellmanFord.relax]
        split <;> split <;> rfl

/-- A stop-free detector path keeps the work endpoints running. -/
theorem actual_running {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) (i : Node) :
    (localAt (r.stateAt n) i).work.stopped = false := by
  induction n with
  | zero =>
    have init : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [init]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        refine (local_stopped_unchanged (actor_step step) ?_).trans ih
        intro j eq
        exact live n j t (eq ▸ hit)
      · rw [other_endpoint step here]
        exact ih

/-- Every outstanding work credit on an actual stop-free execution is
exactly represented by one of its four concrete accounting locations. -/
theorem actual_exact_credit {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (n : Nat) :
    ∀ e, (localAt (r.stateAt n) (G.source e)).outstanding e = returnedCredit G (r.stateAt n) e := by
  induction n with
  | zero => exact (initial_credits run.1).exactCredit
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | stop i => exact (live n i t hit).elim
      | invoke _ x => exact x.elim
      | respond i x => cases x; exact report_credit step ih
      | internal i x =>
        cases x
        exact disengage_credit step (fun i e held => actual_parent_target run n i e held) ih
      | send d frame =>
        cases frame with
        | work m => exact work_send_credit step ih
        | acknowledgment => exact ack_send_credit step ih
      | receive d frame =>
        cases frame with
        | work m => exact work_receive_credit step (actual_running run live n _) ih
        | acknowledgment => exact ack_receive_credit step ih

end DistributedAlgorithms.AsyncBellmanFord.Detector
