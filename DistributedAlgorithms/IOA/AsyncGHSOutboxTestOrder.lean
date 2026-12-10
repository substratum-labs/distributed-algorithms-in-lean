import DistributedAlgorithms.IOA.AsyncGHSOutboxOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Items in the outbox up to a designated packet, with the chosen
Test absent from that prefix. An outbox send can shorten this prefix,
and a wake can append only after it. -/
private def AheadOfTest (box : List (Port × Packet)) (item test : Port × Packet) : Prop :=
  ∃ pre rest, box = pre ++ item :: rest ∧ test ∉ pre ∧ test ≠ item

omit [DecidableEq Node] in
private theorem item_ahead_of_test_step
    {i : Node} {s t : State Port} {action : Action Node Port} {item : Port × Packet}
    {e : Port} {tag : Nat} {name : Option Nat}
    (move : localStep G i s action t)
    (before : AheadOfTest s.outbox item (e,.test tag name)) :
    AheadOfTest t.outbox item (e,.test tag name) ∨ action = .send item.1 item.2 := by
  obtain ⟨pre,rest,splitBox,noTest,different⟩ := before
  cases action with
  | respond _ impossible => exact impossible.elim
  | invoke j input =>
    cases input
    obtain ⟨_,rfl⟩ := move
    left
    unfold wakeInput
    split
    · exact ⟨pre,rest,splitBox,noTest,different⟩
    · unfold wake
      split
      · split
        · exact ⟨pre,rest,splitBox,noTest,different⟩
        · rename_i chosen atPort
          refine ⟨pre,rest ++ [(chosen,.connect 0)],?_,noTest,different⟩
          simp only [emit,select,splitBox,List.append_assoc,List.cons_append]
      · exact ⟨pre,rest,splitBox,noTest,different⟩
  | internal j input =>
    cases input
    have impossible := (List.append_ne_nil_of_right_ne_nil pre (List.cons_ne_nil item rest))
    exact (impossible (splitBox.symm.trans move.2.2.2.2.1)).elim
  | stop | receive =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl ⟨pre,rest,splitBox,noTest,different⟩
  | send p packet =>
    obtain ⟨_,_,tail,front,rfl⟩ := move
    cases pre with
    | nil =>
      have same := (List.cons.inj (front.symm.trans splitBox)).1
      exact Or.inr (by cases same; rfl)
    | cons x xs =>
      have together := List.cons.inj (front.symm.trans splitBox)
      exact Or.inl ⟨xs,rest,together.2,fun member => noTest (List.mem_cons_of_mem x member),different⟩

private theorem item_ahead_of_test_or_already_sent (run : r.IsExecution (network G))
    {i a n item e tag name} (before : a ≤ n)
    (queued : AheadOfTest (r.stateAt a (.inl i)).outbox item (e,.test tag name)) :
    AheadOfTest (r.stateAt n (.inl i)).outbox item (e,.test tag name) ∨
      ∃ b, a ≤ b ∧ b < n ∧ ∃ t, r.events.get? b = some (.send item.1 item.2,t) := by
  induction before with
  | refl => exact Or.inl queued
  | @step j before ih =>
    rcases ih with waiting | ⟨b,ab,bj,t,sent⟩
    · cases event : r.events.get? j with
      | none => exact Or.inl (by simpa only [Path.stateAt,event] using waiting)
      | some hit =>
        obtain ⟨action,t⟩ := hit
        have part : Participates (process G i) (r.stateAt j (.inl i)) action (t (.inl i)) :=
          (run.2 j _ t event).2 (.inl i)
        unfold Participates at part
        split at part
        · exact Or.inl (by simpa only [Path.stateAt,event,part] using waiting)
        · rcases item_ahead_of_test_step part waiting with still | rfl
          · exact Or.inl (by simpa only [Path.stateAt,event] using still)
          · exact Or.inr ⟨j,before,Nat.lt_succ_self j,t,event⟩
    · exact Or.inr ⟨b,ab,bj.trans (Nat.lt_succ_self j),t,sent⟩

/-- If an earlier outbox prefix excludes the chosen Test and ends with
a designated packet, that packet is physically sent before the Test. -/
theorem queued_prefix_precedes_test (run : r.IsExecution (network G))
    {a n wire tag name t item pre rest}
    (sent : r.events.get? n = some (.send wire (.test tag name),t))
    (before : a ≤ n)
    (queued : (r.stateAt a (.inl (G.source wire))).outbox = pre ++ item :: rest)
    (noTest : (wire,Packet.test tag name) ∉ pre)
    (distinct : (wire,Packet.test tag name) ≠ item) :
    ∃ b, a ≤ b ∧ b < n ∧ ∃ u, r.events.get? b = some (.send item.1 item.2,u) := by
  rcases item_ahead_of_test_or_already_sent run before ⟨pre,rest,queued,noTest,distinct⟩ with
    ⟨prior,rest,front,absent,other⟩ | already
  · have part : Participates (process G (G.source wire)) (r.stateAt n (.inl (G.source wire)))
        (.send wire (.test tag name)) (t (.inl (G.source wire))) :=
      (run.2 n _ t sent).2 (.inl (G.source wire))
    have localSend : localStep G (G.source wire) (r.stateAt n (.inl (G.source wire)))
        (.send wire (.test tag name)) (t (.inl (G.source wire))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    obtain ⟨_,_,_,starts,_⟩ := localSend
    cases prior with
    | nil => exact (other (List.cons.inj (starts.symm.trans front)).1).elim
    | cons x xs =>
      have same := (List.cons.inj (starts.symm.trans front)).1
      exact (absent (same ▸ List.mem_cons_self ..)).elim
  · exact already


end DistributedAlgorithms.GHS.Protocol

