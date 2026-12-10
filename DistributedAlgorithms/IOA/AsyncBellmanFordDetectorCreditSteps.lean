import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorOwnership

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

private theorem append_frame {s t : Config Node Edge} {e : Edge} {frame : Frame}
    (move : (network G root w).step s (.send e frame) t) :
    transit t e = transit s e ++ [frame] := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.send e frame) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part

private theorem remove_frame {s t : Config Node Edge} {e : Edge} {frame : Frame}
    (move : (network G root w).step s (.receive e frame) t) :
    transit s e = frame :: transit t e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.receive e frame) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part

private def channelPort : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

private theorem other_channel {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root w).step s a t) (off : channelPort a ≠ some e) :
    transit t e = transit s e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e) := move.2 (.inr e)
  cases a <;> simp_all [channelPort,Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

/-- Sending work moves one credit from the local pending activity into
the physical FIFO and increases that port's outstanding count by one. -/
theorem work_send_credit {s t : Config Node Edge} {d : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.send d (.work m)) t)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,_,_,tail,_,post⟩ := actor_step move
  simp only [actor] at post
  have parentSame (i : Node) : (localAt t i).engagesVia = (localAt s i).engagesVia := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (localAt t i).acknowledgments = (localAt s i).acknowledgments := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      rw [append_frame move,List.countP_append]
      simp [isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold returnedCredit at *
  rw [parentSame,acksSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [post,append_frame move,List.countP_append]
    have one : ([.work m] : List Frame).countP isWork = 1 := by simp [isWork]
    rw [one]
    change Function.update (localAt s (G.source d)).outstanding d
        ((localAt s (G.source d)).outstanding d+1) d = _
    rw [Function.update_self]
    have credit := exactBefore d
    omega
  · have localSame : (localAt t (G.source e)).outstanding e = (localAt s (G.source e)).outstanding e := by
      by_cases sourceSame : G.source d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,here])]
    exact exactBefore e

/-- Receiving an acknowledgment removes the same credit from the
physical reverse FIFO and from the originating port's outstanding count. -/
theorem ack_receive_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root w).step s (.receive d .acknowledgment) t)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,post⟩ := actor_step move
  simp only [actor] at post
  have parentSame (i : Node) : (localAt t i).engagesVia = (localAt s i).engagesVia := by
    by_cases here : G.target d = i
    · subst i
      simp only [post,ackReceived]
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (localAt t i).acknowledgments = (localAt s i).acknowledgments := by
    by_cases here : G.target d = i
    · subst i
      simp only [post,ackReceived]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold returnedCredit at *
  rw [parentSame,acksSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.source_reverse,post,G.reverse_reverse]
    have credit := exactBefore (G.reverse d)
    rw [G.source_reverse,G.reverse_reverse,remove_frame move,List.countP_cons] at credit
    simp only [isAck,ite_true] at credit
    change Function.update (localAt s (G.target d)).outstanding (G.reverse d)
        ((localAt s (G.target d)).outstanding (G.reverse d)-1) (G.reverse d) = _
    rw [Function.update_self]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (localAt t (G.source e)).outstanding e = (localAt s (G.source e)).outstanding e := by
      by_cases sourceSame : G.target d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e

/-- Sending an acknowledgment moves the represented credit from the
receiver's pending acknowledgment count into the physical reverse FIFO. -/
theorem ack_send_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root w).step s (.send d .acknowledgment) t)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,_,positive,post⟩ := actor_step move
  simp only [actor] at positive post
  have parentSame (i : Node) : (localAt t i).engagesVia = (localAt s i).engagesVia := by
    by_cases here : G.source d = i
    · subst i
      simp only [post,ackSent]
    · rw [other_endpoint move here]
  have debtSame (i : Node) : (localAt t i).outstanding = (localAt s i).outstanding := by
    by_cases here : G.source d = i
    · subst i
      simp only [post,ackSent]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [append_frame move,List.countP_append,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold returnedCredit at *
  rw [parentSame,debtSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.target_reverse,post,G.reverse_reverse,append_frame move,List.countP_append]
    have credit := exactBefore (G.reverse d)
    rw [G.target_reverse,G.reverse_reverse] at credit
    have updated : (ackSent d (localAt s (G.source d))).acknowledgments d =
        (localAt s (G.source d)).acknowledgments d-1 := by simp [ackSent]
    rw [updated]
    have counted : ([.acknowledgment] : List Frame).countP isAck = 1 := by simp [isAck]
    rw [counted]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (localAt t (G.target e)).acknowledgments (G.reverse e) =
        (localAt s (G.target e)).acknowledgments (G.reverse e) := by
      by_cases sourceSame : G.source d = G.target e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm other) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e

/-- A running work receiver consumes one transit item and transfers that
credit to its new parent latch or to a pending acknowledgment. -/
theorem work_receive_credit {s t : Config Node Edge} {d : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.receive d (.work m)) t)
    (running : (localAt s (G.target d)).work.stopped = false)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,post⟩ := actor_step move
  simp only [actor] at post
  have notStopped : (localAt s (G.target d)).work.stopped ≠ true := by simp [running]
  have debtSame (i : Node) : (localAt t i).outstanding = (localAt s i).outstanding := by
    by_cases here : G.target d = i
    · subst i
      rw [post,workReceived,ite_eq_right notStopped]
      split <;> rfl
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  have readyOrNone : ¬(G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome) →
      (localAt s (G.target d)).engagesVia = none := by
    intro inactive
    cases status : (localAt s (G.target d)).engagesVia with
    | none => rfl
    | some link => exact (inactive (Or.inr (by simp [status]))).elim
  intro e
  have credit := exactBefore e
  unfold returnedCredit at credit ⊢
  rw [debtSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [remove_frame move,List.countP_cons] at credit
    simp only [isWork,ite_true] at credit
    rw [post,workReceived,ite_eq_right notStopped]
    by_cases active : G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome
    · rw [ite_eq_left active]
      change _ = _ + (if (localAt s (G.target d)).engagesVia = some d then 1 else 0) +
        Function.update (localAt s (G.target d)).acknowledgments (G.reverse d)
          ((localAt s (G.target d)).acknowledgments (G.reverse d)+1) (G.reverse d) + _
      rw [Function.update_self]
      omega
    · rw [ite_eq_right active]
      have fresh := readyOrNone active
      simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at credit
      simp only [ite_true]
      omega
  · rw [other_channel move (by simp [channelPort,here])]
    by_cases receiver : G.target d = G.target e
    · rw [← receiver,post,workReceived,ite_eq_right notStopped]
      rw [← receiver] at credit
      by_cases active : G.target d = root ∨ (localAt s (G.target d)).engagesVia.isSome
      · rw [ite_eq_left active]
        have different : G.reverse e ≠ G.reverse d := by
          intro equal
          apply here
          rw [← G.reverse_reverse d,← G.reverse_reverse e,equal]
        change _ = _ + (if (localAt s (G.target d)).engagesVia = some e then 1 else 0) +
          Function.update (localAt s (G.target d)).acknowledgments (G.reverse d)
            ((localAt s (G.target d)).acknowledgments (G.reverse d)+1) (G.reverse e) + _
        rw [Function.update_of_ne different]
        exact credit
      · rw [ite_eq_right active]
        have fresh := readyOrNone active
        simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at credit
        simp [Option.some.injEq,here,credit]
    · rw [other_endpoint move receiver]
      exact credit

/-- Disengaging converts the withheld acknowledgment into a local
acknowledgment waiting on the reverse port. -/
theorem disengage_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root w).step s (.internal i ()) t)
    (parentAt : ∀ v e, (localAt s v).engagesVia = some e → G.target e = v)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,_,_,_,parent,held,post⟩ := actor_step move
  simp only [actor] at held post
  have targets := parentAt i parent held
  have debtSame (j : Node) : (localAt t j).outstanding = (localAt s j).outstanding := by
    by_cases active : i = j
    · subst j
      simp only [post,returnToParent]
    · rw [other_endpoint move active]
  have channelSame (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  have credit := exactBefore e
  unfold returnedCredit at credit ⊢
  rw [debtSame,channelSame,channelSame]
  by_cases target : G.target e = i
  · rw [target,post]
    rw [target,held] at credit
    by_cases same : e = parent
    · subst e
      simp only [ite_true] at credit
      simp only [returnToParent,reduceCtorEq,ite_false,Nat.add_zero,Function.update_self]
      omega
    · have different : G.reverse e ≠ G.reverse parent := by
        intro equal
        apply same
        rw [← G.reverse_reverse e,← G.reverse_reverse parent,equal]
      simp only [Option.some.injEq,Ne.symm same,ite_false,Nat.add_zero] at credit
      simp only [returnToParent,reduceCtorEq,ite_false,Nat.add_zero,Function.update_of_ne different]
      exact credit
  · rw [other_endpoint move (Ne.symm target)]
    exact credit

/-- A report changes only the report bit, so it does not change credit. -/
theorem report_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root w).step s (.respond i ()) t)
    (exactBefore : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e) :
    ∀ e, (localAt t (G.source e)).outstanding e = returnedCredit G t e := by
  obtain ⟨_,_,_,_,_,post⟩ := actor_step move
  simp only [actor] at post
  have same (j : Node) :
      (localAt t j).outstanding = (localAt s j).outstanding ∧
      (localAt t j).engagesVia = (localAt s j).engagesVia ∧
      (localAt t j).acknowledgments = (localAt s j).acknowledgments := by
    by_cases atReporter : i = j
    · subst j
      simp [post]
    · rw [other_endpoint move atReporter]
      simp
  have channelSame (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  unfold returnedCredit at *
  rw [(same (G.source e)).1,(same (G.target e)).2.1,(same (G.target e)).2.2,channelSame,channelSame]
  exact exactBefore e

end DistributedAlgorithms.AsyncBellmanFord.Detector
