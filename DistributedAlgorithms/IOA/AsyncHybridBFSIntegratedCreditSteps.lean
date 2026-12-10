import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedSteps

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)


variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

theorem append_frame {s t : Config Node Edge} {e : Edge} {frame : Frame}
    (move : (network G root b old parents).step s (.send e frame) t) :
    transit t e = transit s e ++ [frame] := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.send e frame) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part

theorem remove_frame {s t : Config Node Edge} {e : Edge} {frame : Frame}
    (move : (network G root b old parents).step s (.receive e frame) t) :
    transit s e = frame :: transit t e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.receive e frame) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part

def channelPort : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem other_channel {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root b old parents).step s a t) (off : channelPort a ≠ some e) :
    transit t e = transit s e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e) := move.2 (.inr e)
  cases a <;> simp_all [channelPort,Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

/-- Sending work moves one credit from the local pending activity into
the physical FIFO and increases that port's outstanding count by one. -/
theorem work_send_credit {s t : Config Node Edge} {d : Edge} {m : Job}
    (move : (network G root b old parents).step s (.send d (.work m)) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  have effect : ∃ current : LocalState Edge,
      (node t (G.source d)) = {current with outstanding := Function.update (node s (G.source d)).outstanding d ((node s (G.source d)).outstanding d+1)} ∧
      current.engagedVia = (node s (G.source d)).engagedVia ∧
      current.acks = (node s (G.source d)).acks := by
    have action := actor_step move
    cases m with
    | wake tag =>
      obtain ⟨_,_,_,_,_,post⟩ := action
      simp only [actor] at post
      refine ⟨node t (G.source d), ?_⟩
      rw [post]
      exact ⟨rfl,rfl,rfl⟩
    | search _ | register _ =>
      obtain ⟨_,_,_,_,_,post⟩ := action
      simp only [actor] at post
      refine ⟨node t (G.source d), ?_⟩
      rw [post]
      exact ⟨rfl,rfl,rfl⟩
  obtain ⟨current,post,engagement,acknowledgments⟩ := effect
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
      exact engagement
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (node t i).acks = (node s i).acks := by
    by_cases here : G.source d = i
    · subst i
      rw [post]
      exact acknowledgments
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      rw [append_frame move,List.countP_append]
      simp [isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,acksSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [post,append_frame move,List.countP_append]
    have one : ([.work m] : List Frame).countP isWork = 1 := by simp [isWork]
    rw [one]
    change Function.update (node s (G.source d)).outstanding d
        ((node s (G.source d)).outstanding d+1) d = _
    rw [Function.update_self]
    have priorCredit := exactBefore d
    omega
  · have localSame : (node t (G.source e)).outstanding e = (node s (G.source e)).outstanding e := by
      by_cases sourceSame : G.source d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,here])]
    exact exactBefore e

/-- Receiving an acknowledgment removes the same credit from the
physical reverse FIFO and from the originating port's outstanding count. -/
theorem ack_receive_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root b old parents).step s (.receive d .acknowledgment) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,post⟩ := actor_step move
  simp only [actor] at post
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.target d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have acksSame (i : Node) : (node t i).acks = (node s i).acks := by
    by_cases here : G.target d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,acksSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.source_reverse,post,G.reverse_reverse]
    have priorCredit := exactBefore (G.reverse d)
    rw [G.source_reverse,G.reverse_reverse,remove_frame move,List.countP_cons] at priorCredit
    simp only [isAck,ite_true] at priorCredit
    change Function.update (node s (G.target d)).outstanding (G.reverse d)
        ((node s (G.target d)).outstanding (G.reverse d)-1) (G.reverse d) = _
    rw [Function.update_self]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (node t (G.source e)).outstanding e = (node s (G.source e)).outstanding e := by
      by_cases sourceSame : G.target d = G.source e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm here) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e

/-- Sending an acknowledgment moves the represented credit from the
receiver's pending acknowledgment count into the physical reverse FIFO. -/
theorem ack_send_credit {s t : Config Node Edge} {d : Edge}
    (move : (network G root b old parents).step s (.send d .acknowledgment) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,positive,post⟩ := actor_step move
  simp only [actor] at positive post
  have parentSame (i : Node) : (node t i).engagedVia = (node s i).engagedVia := by
    by_cases here : G.source d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have debtSame (i : Node) : (node t i).outstanding = (node s i).outstanding := by
    by_cases here : G.source d = i
    · subst i
      simp only [post]
    · rw [other_endpoint move here]
  have transitWork (e : Edge) : (transit t e).countP isWork = (transit s e).countP isWork := by
    by_cases here : d = e
    · subst e
      simp [append_frame move,List.countP_append,isWork]
    · rw [other_channel move (by simp [channelPort,here])]
  intro e
  unfold credit at *
  rw [parentSame,debtSame,transitWork]
  by_cases here : G.reverse d = e
  · subst e
    rw [G.target_reverse,G.reverse_reverse,append_frame move,List.countP_append]
    have priorCredit := exactBefore (G.reverse d)
    rw [G.target_reverse,G.reverse_reverse] at priorCredit
    have updated : (node t (G.source d)).acks d =
        (node s (G.source d)).acks d-1 := by simp [post]
    rw [updated]
    have counted : ([.acknowledgment] : List Frame).countP isAck = 1 := by simp [isAck]
    rw [counted]
    omega
  · have other : d ≠ G.reverse e := fun same => here (by rw [same,G.reverse_reverse])
    have localSame : (node t (G.target e)).acks (G.reverse e) =
        (node s (G.target e)).acks (G.reverse e) := by
      by_cases sourceSame : G.source d = G.target e
      · rw [← sourceSame,post]
        exact Function.update_of_ne (Ne.symm other) _ _
      · rw [other_endpoint move sourceSame]
    rw [localSame,other_channel move (by simp [channelPort,other])]
    exact exactBefore e

/-- A running work receiver consumes one transit item and transfers that
credit to its new parent latch or to a pending acknowledgment. -/
theorem work_receive_credit {s t : Config Node Edge} {d : Edge} {m : Job}
    (move : (network G root b old parents).step s (.receive d (.work m)) t)
    (running : (node s (G.target d)).stopped = false)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  have action : localStep G root b old parents (G.target d) (node s (G.target d))
      (.receive d (.work m)) (node t (G.target d)) := actor_step move
  obtain ⟨_,post⟩ := action
  have notStopped : (node s (G.target d)).stopped ≠ true := by simp [running]
  let p := perform G b old parents (G.target d) d m (node s (G.target d))
  obtain ⟨engagement,oldDebt,acks,_⟩ := handled_wake_fields (G := G) (b := b)
    (old := old) (parents := parents) (G.target d) d m (node s (G.target d))
  change p.engagedVia = _ at engagement
  change p.outstanding = _ at oldDebt
  change p.acks = _ at acks
  have receiverPost : node t (G.target d) =
      if G.target d = root ∨ (node s (G.target d)).engagedVia.isSome then
        {p with acks := Function.update (node s (G.target d)).acks (G.reverse d) ((node s (G.target d)).acks (G.reverse d)+1)}
      else {p with engagedVia := some d} := by
    rw [post,receiveWork,ite_eq_right notStopped,engageOrAck]
    change (if G.target d = root ∨ p.engagedVia.isSome then
      {p with acks := Function.update p.acks (G.reverse d) (p.acks (G.reverse d)+1)}
      else {p with engagedVia := some d}) = _
    simp only [engagement,acks]
  have debtSame (i : Node) : (node t i).outstanding = (node s i).outstanding := by
    by_cases here : G.target d = i
    · subst i
      rw [receiverPost]
      split
      · exact oldDebt
      · exact oldDebt
    · rw [other_endpoint move here]
  have transitAcks (e : Edge) : (transit t e).countP isAck = (transit s e).countP isAck := by
    by_cases here : d = e
    · subst e
      simp [remove_frame move,isAck]
    · rw [other_channel move (by simp [channelPort,here])]
  have readyOrNone : ¬(G.target d = root ∨ (node s (G.target d)).engagedVia.isSome) →
      (node s (G.target d)).engagedVia = none := by
    intro inactive
    cases status : (node s (G.target d)).engagedVia with
    | none => rfl
    | some link => exact (inactive (Or.inr (by simp [status]))).elim
  intro e
  have priorCredit := exactBefore e
  unfold credit at priorCredit ⊢
  rw [debtSame,transitAcks]
  by_cases here : d = e
  · subst e
    rw [remove_frame move,List.countP_cons] at priorCredit
    simp only [isWork,ite_true] at priorCredit
    rw [receiverPost]
    by_cases active : G.target d = root ∨ (node s (G.target d)).engagedVia.isSome
    · rw [ite_eq_left active]
      simp only [engagement]
      change _ = _ + (if (node s (G.target d)).engagedVia = some d then 1 else 0) +
        Function.update (node s (G.target d)).acks (G.reverse d)
          ((node s (G.target d)).acks (G.reverse d)+1) (G.reverse d) + _
      rw [Function.update_self]
      omega
    · rw [ite_eq_right active]
      have fresh := readyOrNone active
      simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at priorCredit
      simp only [ite_true,acks]
      omega
  · rw [other_channel move (by simp [channelPort,here])]
    by_cases receiver : G.target d = G.target e
    · rw [← receiver,receiverPost]
      rw [← receiver] at priorCredit
      by_cases active : G.target d = root ∨ (node s (G.target d)).engagedVia.isSome
      · rw [ite_eq_left active]
        simp only [engagement]
        have different : G.reverse e ≠ G.reverse d := by
          intro equal
          apply here
          rw [← G.reverse_reverse d,← G.reverse_reverse e,equal]
        change _ = _ + (if (node s (G.target d)).engagedVia = some e then 1 else 0) +
          Function.update (node s (G.target d)).acks (G.reverse d)
            ((node s (G.target d)).acks (G.reverse d)+1) (G.reverse e) + _
        rw [Function.update_of_ne different]
        exact priorCredit
      · rw [ite_eq_right active]
        have fresh := readyOrNone active
        simp only [fresh,reduceCtorEq,ite_false,Nat.add_zero] at priorCredit
        simp [Option.some.injEq,here,acks,priorCredit]
    · rw [other_endpoint move receiver]
      exact priorCredit

/-- Disengaging converts the withheld acknowledgment into a local
acknowledgment waiting on the reverse port. -/
theorem disengage_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root b old parents).step s (.internal i .release) t)
    (parentAt : ∀ v e, (node s v).engagedVia = some e → G.target e = v)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,_,_,parent,held,post⟩ := actor_step move
  simp only [actor] at held post
  have targets := parentAt i parent held
  have debtSame (j : Node) : (node t j).outstanding = (node s j).outstanding := by
    by_cases active : i = j
    · subst j
      simp only [post]
    · rw [other_endpoint move active]
  have channelSame (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  have priorCredit := exactBefore e
  unfold credit at priorCredit ⊢
  rw [debtSame,channelSame,channelSame]
  by_cases target : G.target e = i
  · rw [target,post]
    rw [target,held] at priorCredit
    by_cases same : e = parent
    · subst e
      simp only [ite_true] at priorCredit
      simp only [reduceCtorEq,ite_false,Nat.add_zero,Function.update_self]
      omega
    · have different : G.reverse e ≠ G.reverse parent := by
        intro equal
        apply same
        rw [← G.reverse_reverse e,← G.reverse_reverse parent,equal]
      simp only [Option.some.injEq,Ne.symm same,ite_false,Nat.add_zero] at priorCredit
      simp only [reduceCtorEq,ite_false,Nat.add_zero,Function.update_of_ne different]
      exact priorCredit
  · rw [other_endpoint move (Ne.symm target)]
    exact priorCredit

/-- A report changes only the report bit, so it does not change credit. -/
theorem report_credit {s t : Config Node Edge} {i : Node}
    (move : (network G root b old parents).step s (.respond i ()) t)
    (exactBefore : ∀ e, (node s (G.source e)).outstanding e = credit G s e) :
    ∀ e, (node t (G.source e)).outstanding e = credit G t e := by
  obtain ⟨_,_,_,_,_,_,post⟩ := actor_step move
  simp only [actor] at post
  have same (j : Node) :
      (node t j).outstanding = (node s j).outstanding ∧
      (node t j).engagedVia = (node s j).engagedVia ∧
      (node t j).acks = (node s j).acks := by
    by_cases atReporter : i = j
    · subst j
      simp [post]
    · rw [other_endpoint move atReporter]
      simp
  have channelSame (e : Edge) : transit t e = transit s e :=
    other_channel move (by simp [channelPort])
  intro e
  unfold credit at *
  rw [(same (G.source e)).1,(same (G.target e)).2.1,(same (G.target e)).2.2,channelSame,channelSame]
  exact exactBefore e

end DistributedAlgorithms.HybridBFS.Integrated

