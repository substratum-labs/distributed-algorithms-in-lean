import DistributedAlgorithms.IOA.AsyncHybridBFSControlReport

namespace DistributedAlgorithms.HybridBFS.Control

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
def sentOn (e : Edge) (keep : Frame → Bool) (r : Path (Config Node Edge) (Act Node Edge)) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? k with
    | some (.send d m,_) => decide (d = e) && keep m
    | _ => false

omit [DecidableEq Node] in
def recvOn (e : Edge) (keep : Frame → Bool) (r : Path (Config Node Edge) (Act Node Edge)) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? k with
    | some (.receive d m,_) => decide (d = e) && keep m
    | _ => false

/-- FIFO accounting preserves the exact number of work or acknowledgment
occurrences, including repeated equal payloads on the same port. -/
theorem channel_traffic_balance (run : r.IsExecution (network G root b old parents))
    (e : Edge) (keep : Frame → Bool) (n : Nat) :
    recvOn e keep r n + (transit (r.stateAt n) e).countP keep = sentOn e keep r n := by
  induction n with
  | zero =>
    have empty : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [sentOn,recvOn,Word.rank,empty]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,recvOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x => exact x.elim
      | respond | stop | internal =>
        rw [other_channel move (by simp [channelPort])]
        simpa [sentOn,recvOn,Word.rank,hit] using ih
      | send d m =>
        by_cases here : d = e
        · subst d
          have inc : sentOn e keep r (n+1) = sentOn e keep r n + (if keep m then 1 else 0) := by
            simp [sentOn,Word.rank,hit]
          have same : recvOn e keep r (n+1) = recvOn e keep r n := by simp [recvOn,Word.rank,hit]
          rw [inc,same,append_frame move,List.countP_append]
          simp only [List.countP_cons,List.countP_nil,Nat.zero_add]
          omega
        · rw [other_channel move (by simp [channelPort,here])]
          simpa [sentOn,recvOn,Word.rank,hit,here] using ih
      | receive d m =>
        by_cases here : d = e
        · subst d
          have inc : recvOn e keep r (n+1) = recvOn e keep r n + (if keep m then 1 else 0) := by
            simp [recvOn,Word.rank,hit]
          have same : sentOn e keep r (n+1) = sentOn e keep r n := by simp [sentOn,Word.rank,hit]
          rw [inc,same]
          rw [remove_frame move,List.countP_cons] at ih
          omega
        · rw [other_channel move (by simp [channelPort,here])]
          simpa [sentOn,recvOn,Word.rank,hit,here] using ih

/-- Sending work increases the debt on exactly its port. Receiving an
acknowledgment subtracts one on the paired work port. -/
private theorem outstanding_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) (e : Edge) :
    (node t (G.source e)).outstanding e =
      ((node s (G.source e)).outstanding e + (match a with
        | .send d (.work _) => if d = e then 1 else 0
        | _ => 0)) - (match a with
        | .receive d .acknowledgment => if G.reverse d = e then 1 else 0
        | _ => 0) := by
  by_cases here : actor G a = G.source e
  · have localMove := actor_step move
    rw [← here]
    cases a with
    | invoke _ x => exact x.elim
    | respond j x =>
      cases x
      obtain ⟨_,_,_,_,_,_,post⟩ := localMove
      rw [post]
      rfl
    | stop j =>
      obtain ⟨_,post⟩ := localMove
      rw [post]
      rfl
    | internal i cmd =>
      cases cmd with
      | begin =>
        obtain ⟨_,_,_,_,post⟩ := localMove
        rw [post]
        exact congrFun (activate_credit_fields (G := G) (b := b) (old := old)
          (parents := parents) i (node s i)).2.1 e
      | release =>
        obtain ⟨_,_,_,_,_,_,post⟩ := localMove
        rw [post]
        rfl
    | send d frame =>
      cases frame with
      | acknowledgment =>
        obtain ⟨_,_,_,post⟩ := localMove
        rw [post]
        rfl
      | work job =>
        cases job <;>
          obtain ⟨_,_,_,_,_,post⟩ := localMove <;> rw [post] <;>
          by_cases atPort : d = e
        all_goals first
          | subst d; simp
          | have off := Ne.symm atPort
            simp [atPort,Function.update_of_ne off]
    | receive d frame =>
      cases frame with
      | acknowledgment =>
        obtain ⟨_,post⟩ := localMove
        rw [post]
        by_cases atPort : G.reverse d = e
        · simp [atPort]
        · simp [atPort,Function.update_of_ne (Ne.symm atPort)]
      | work job =>
        obtain ⟨_,post⟩ := localMove
        rw [post]
        simp only [receiveWork]
        by_cases stopped : (node s (G.target d)).stopped = true
        · simp [actor,stopped]
        · change (receiveWork G root b old parents (G.target d) d job (node s (G.target d))).outstanding e =
            (node s (G.target d)).outstanding e
          rw [receiveWork,ite_eq_right stopped]
          unfold engageOrAck
          have keep := congrFun (handled_wake_fields (G := G) (b := b) (old := old)
            (parents := parents) (G.target d) d job (node s (G.target d))).2.1 e
          split <;> exact keep
  · rw [other_endpoint move here]
    cases a with
    | invoke _ x => exact x.elim
    | respond | stop | internal => rfl
    | send d frame =>
      cases frame with
      | acknowledgment => rfl
      | work job =>
        have off : d ≠ e := fun equal => here (equal ▸ rfl)
        simp [off]
    | receive d frame =>
      cases frame with
      | work job => rfl
      | acknowledgment =>
        have off : G.reverse d ≠ e := fun equal => here ((congrArg G.source equal) ▸ (G.source_reverse d).symm)
        simp [off]

theorem outstanding_traffic_balance (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (e : Edge) (n : Nat) :
    (node (r.stateAt n) (G.source e)).outstanding e + recvOn (G.reverse e) isAck r n =
      sentOn e isWork r n := by
  induction n with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = makeInitial old parents (G.source e) := run.1 (.inl _)
    simp [init,makeInitial,sentOn,recvOn,Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,recvOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit,outstanding_step move]
      cases a with
      | invoke _ x => exact x.elim
      | stop | respond | internal =>
        simpa [sentOn,recvOn,Word.rank,hit] using ih
      | send d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,recvOn,Word.rank,hit,isWork] using ih
        | work job =>
          by_cases atPort : d = e <;> simp [sentOn,recvOn,Word.rank,hit,isWork,atPort] at ih ⊢ <;> omega
      | receive d frame =>
        cases frame with
        | work job =>
          simpa [sentOn,recvOn,Word.rank,hit,isAck] using ih
        | acknowledgment =>
          by_cases same : d = G.reverse e
          · subst d
            have debt := actual_exact_credit run live n e
            unfold credit at debt
            rw [remove_frame move,List.countP_cons] at debt
            simp only [isAck,ite_true] at debt
            have positive : 0 < (node (r.stateAt n) (G.source e)).outstanding e := by omega
            simp [sentOn,recvOn,Word.rank,hit,isAck,G.reverse_reverse] at ih ⊢
            omega
          · have other : G.reverse d ≠ e := fun eq => same (by rw [← eq,G.reverse_reverse])
            simpa [sentOn,recvOn,Word.rank,hit,isAck,same,other] using ih

/-- Each acknowledgment is charged to one actual work delivery, which
is itself charged to a prior work send on the paired port. -/
theorem actual_ack_cost (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (e : Edge) (n : Nat) :
    sentOn (G.reverse e) isAck r n ≤ recvOn e isWork r n ∧
      recvOn e isWork r n ≤ sentOn e isWork r n ∧
      recvOn (G.reverse e) isAck r n ≤ sentOn (G.reverse e) isAck r n := by
  have sent := channel_traffic_balance run e isWork n
  have returned := channel_traffic_balance run (G.reverse e) isAck n
  have debt := outstanding_traffic_balance run live e n
  have accounted := actual_exact_credit run live n e
  unfold credit at accounted
  omega

end DistributedAlgorithms.HybridBFS.Control
