import DistributedAlgorithms.IOA.AsyncHybridBFSEpochNetworkProjection

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem actor_fields {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s a t) (mapped : blockAction a = some label) :
    let i := actor G a
    node t i = node s i ∨
      (node t i).epoch = epoch ∧ (node t i).startDepth = old i ∧
      (node t i).startParent = parents i ∧ (node t i).finished = false := by
  have actual := actor_step move
  have updated (i : Node) (atEpoch : (node s i).epoch = epoch) (next : Integrated.LocalState Edge)
      (post : node t i = {node s i with core := next}) :
      (node t i).epoch = epoch ∧ (node t i).startDepth = old i ∧
        (node t i).startParent = parents i ∧ (node t i).finished = false := by
    have depth := valid.depths i
    have parent := valid.parents_eq i
    rw [phase_view_current atEpoch] at depth parent
    rw [post]
    exact ⟨atEpoch,depth,parent,valid.unfinished i⟩
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond => contradiction
  | internal i c =>
    change localStep G root width i (node s i) (.internal i c) (node t i) at actual
    cases c with
    | finish | advance => contradiction
    | close =>
      obtain ⟨_,_,next,inner,post⟩ := actual
      have atRoot : i = root := inner.2.1
      exact Or.inr (updated i (atRoot ▸ valid.rootEpoch) next post)
    | block c =>
      obtain ⟨_,_,next,inner,post⟩ := actual
      have atEpoch : (node s i).epoch = epoch := by
        cases c with
        | begin =>
          have atRoot : i = root := inner.2.1
          exact atRoot ▸ valid.rootEpoch
        | release =>
          by_contra different
          have bounded := valid.epochBound i
          have older : (node s i).epoch < epoch := by omega
          obtain ⟨e,held,_⟩ := inner.2.2.2.2
          rw [(valid.dormant i older).1] at held
          contradiction
      exact Or.inr (updated i atEpoch next post)
  | send e p =>
    change localStep G root width (G.source e) (node s (G.source e)) (.send e p)
      (node t (G.source e)) at actual
    obtain ⟨tag,payload⟩ := p
    have activeTag := block_send_current valid move (by
      intro bad
      change payload = .finish at bad
      subst payload
      contradiction)
    have atEpoch : (node s (G.source e)).epoch = epoch := actual.2.1.symm.trans activeTag
    obtain ⟨_,_,changes⟩ := actual
    cases payload with
    | finish => contradiction
    | work job =>
      obtain ⟨_,next,_,post⟩ := changes
      exact Or.inr (updated _ atEpoch next post)
    | ack bit =>
      obtain ⟨_,_,next,_,post⟩ := changes
      exact Or.inr (updated _ atEpoch next post)
  | receive e p =>
    have tag := (block_receive_current valid move).1
    obtain ⟨k,payload⟩ := p
    change k = epoch at tag
    subst k
    change localStep G root width (G.target e) (node s (G.target e)) (.receive e ⟨epoch,payload⟩)
      (node t (G.target e)) at actual
    have active := valid.running (G.target e)
    have unfinished := valid.unfinished (G.target e)
    simp only [actor]
    cases payload with
    | finish => contradiction
    | ack bit =>
      by_cases same : (node s (G.target e)).epoch = epoch
      · have depth := valid.depths (G.target e)
        have parent := valid.parents_eq (G.target e)
        rw [phase_view_current same] at depth parent
        right
        rw [actual.2]
        simp [receivePacket,active,unfinished,same,depth,parent]
      · exact Or.inl (by rw [actual.2]; simp [receivePacket,active,unfinished,Ne.symm same])
    | work job =>
      have allow (older : (node s (G.target e)).epoch < epoch) :
          G.target e ≠ root ∧ localDrained G (G.target e) (node s (G.target e)) := by
        refine ⟨?_,valid.dormant _ older⟩
        intro atRoot
        rw [atRoot,valid.rootEpoch] at older
        omega
      have projected := project_current_work_receive actual active unfinished
        (valid.epochBound _) allow (valid.depths _) (valid.parents_eq _)
      refine Or.inr ⟨projected.1,projected.2.1,projected.2.2.1,?_⟩
      rw [actual.2]
      by_cases same : (node s (G.target e)).epoch = epoch
      · simp [receivePacket,active,unfinished,same,acceptWork]
      · have bounded := valid.epochBound (G.target e)
        have older : (node s (G.target e)).epoch < epoch := by omega
        have admitted := allow older
        simp [receivePacket,active,unfinished,Ne.symm same,older,admitted.1,admitted.2,acceptWork,reset]

private theorem block_label_keeps_running {i : Node} {s t : Integrated.LocalState Edge}
    {a : Integrated.Act Node Edge}
    (move : Integrated.localStep G root (blockAt width epoch) old parents i s a t)
    (active : s.stopped = false) (notStop : ∀ j, a ≠ .stop j) : t.stopped = false := by
  have activated : (Integrated.activate G (blockAt width epoch) old i s).stopped = s.stopped := by
    unfold Integrated.activate
    split <;> rfl
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop j => exact (notStop j rfl).elim
  | respond j response =>
    cases response
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact active
  | internal j c =>
    cases c with
    | begin => obtain ⟨_,_,_,_,rfl⟩ := move; exact activated.trans active
    | release => obtain ⟨_,_,_,_,_,_,rfl⟩ := move; exact active
  | send e f =>
    cases f with
    | acknowledgment => obtain ⟨_,_,_,rfl⟩ := move; exact active
    | work job => cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := move <;> exact active
  | receive e f =>
    cases f with
    | acknowledgment => obtain ⟨_,rfl⟩ := move; exact active
    | work job =>
      obtain ⟨_,rfl⟩ := move
      have same := (Integrated.handled_wake_fields (G := G) (b := blockAt width epoch)
        (old := old) (parents := parents) i e job s).2.2.2
      unfold Integrated.receiveWork
      rw [ite_eq_right (by simp [active])]
      unfold Integrated.engageOrAck
      split <;> exact same.trans active

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem projection_is_not_stop {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (mapped : blockAction a = some label) (j : Node) : label ≠ .stop j := by
  intro stop
  subst label
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond => contradiction
  | internal _ cmd => cases cmd <;> simp [blockAction] at mapped
  | send e p | receive e p =>
    obtain ⟨tag,payload⟩ := p
    cases payload <;> simp [blockAction,blockFrame] at mapped

private theorem physical_wire_tags_preserved {s t : Config Node Edge} {a : Act Node Edge}
    {label : Integrated.Act Node Edge} (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s a t) (mapped : blockAction a = some label) :
    ∀ e p, p ∈ transit t e → p.epoch = epoch ∧ p.payload ≠ .finish := by
  intro e p member
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) a (transit t e) := move.2 (.inr e)
  cases a with
  | invoke _ x => exact x.elim
  | stop | respond => contradiction
  | internal i cmd =>
    have same : transit t e = transit s e := by
      simpa [Participates,PointToPoint.port,LabeledFIFO.channel] using part
    exact valid.tagged e p (same ▸ member)
  | send d packet =>
    by_cases here : d = e
    · subst d
      have added : transit t e = transit s e ++ [packet] := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      rw [added,List.mem_append,List.mem_singleton] at member
      rcases member with oldMember | rfl
      · exact valid.tagged e p oldMember
      · have ordinary : p.payload ≠ .finish := by
          intro bad
          have impossible : blockAction (.send e p : Act Node Edge) = none := by
            simp [blockAction,bad,blockFrame]
          rw [impossible] at mapped
          contradiction
        exact ⟨block_send_current valid move ordinary,ordinary⟩
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,here] using part
      exact valid.tagged e p (same ▸ member)
  | receive d packet =>
    by_cases here : d = e
    · subst d
      have removed : transit s e = packet :: transit t e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using part
      exact valid.tagged e p (removed.symm ▸ List.mem_cons_of_mem _ member)
    · have same : transit t e = transit s e := by
        simpa [Participates,PointToPoint.port,LabeledFIFO.channel,here] using part
      exact valid.tagged e p (same ▸ member)

theorem in_block_preserved {s t : Config Node Edge} {a : Act Node Edge}
    {label : Integrated.Act Node Edge} (valid : InBlock G root epoch old parents s)
    (move : (network G root width).step s a t) (mapped : blockAction a = some label) :
    InBlock G root epoch old parents t := by
  have fields (i : Node) : node t i = node s i ∨
      (node t i).epoch = epoch ∧ (node t i).startDepth = old i ∧
      (node t i).startParent = parents i ∧ (node t i).finished = false := by
    by_cases here : actor G a = i
    · subst i
      exact actor_fields valid move mapped
    · exact Or.inl (other_endpoint move here)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,physical_wire_tags_preserved valid move mapped⟩
  · rcases fields root with same | ⟨active,_,_,_⟩
    · rw [same,valid.rootEpoch]
    · exact active
  · intro i
    rcases fields i with same | ⟨atEpoch,_,_,_⟩
    · rw [same,valid.running]
    · by_cases here : actor G a = i
      · subst i
        have inside := phase_network_projects valid move mapped
        have localMove := Integrated.actor_step inside
        -- Both physical and projected actions have this unique actor.
        have sameActor : Integrated.actor G label = actor G a := by
          cases a with
          | invoke _ x => exact x.elim
          | stop | respond => contradiction
          | internal _ cmd => cases cmd <;> first | contradiction | cases Option.some.inj mapped; rfl
          | send e p | receive e p =>
            obtain ⟨k,body⟩ := p
            cases body <;> first | contradiction | cases Option.some.inj mapped; rfl
        rw [sameActor] at localMove
        have before : (phaseView epoch (node s (actor G a))).core.stopped = false := by
          unfold phaseView
          split <;> exact valid.running _
        have after := block_label_keeps_running localMove before (projection_is_not_stop mapped)
        change (phaseView epoch (node t (actor G a))).core.stopped = false at after
        rwa [phase_view_current atEpoch] at after
      · rw [other_endpoint move here,valid.running]
  · intro i
    rcases fields i with same | ⟨_,_,_,unfinished⟩
    · rw [same,valid.unfinished]
    · exact unfinished
  · intro i
    rcases fields i with same | ⟨atEpoch,_,_,_⟩
    · rw [same]
      exact valid.epochBound i
    · exact atEpoch.le
  · intro i older
    rcases fields i with same | ⟨atEpoch,_,_,_⟩
    · rw [same] at older ⊢
      exact valid.dormant i older
    · rw [atEpoch] at older
      omega
  · intro i
    rcases fields i with same | ⟨atEpoch,depth,_,_⟩
    · rw [same,valid.depths]
    · rwa [phase_view_current atEpoch]
  · intro i
    rcases fields i with same | ⟨atEpoch,_,parent,_⟩
    · rw [same,valid.parents_eq]
    · rwa [phase_view_current atEpoch]


end DistributedAlgorithms.HybridBFS.Epochs

