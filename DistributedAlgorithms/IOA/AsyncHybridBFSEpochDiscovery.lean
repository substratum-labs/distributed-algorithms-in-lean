import DistributedAlgorithms.IOA.AsyncHybridBFSEpochHandoff

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def acknowledgmentBit (p : Packet) : Option Bool :=
  match p.payload with
  | .ack flag => some flag
  | _ => none

def blockDiscovery (epoch : Nat) (s : Config Node Edge) : Integrated.Discovery Node Edge :=
  ⟨fun i => (phaseView epoch (node s i)).found,fun e => (transit s e).filterMap acknowledgmentBit⟩

private theorem received_packet_head {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.receive e p) t) :
    transit s e = p :: transit t e := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.receive e p) (transit t e) := step.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using physical

private theorem appended_packet {s t : Config Node Edge} {e : Edge} {p : Packet}
    (step : (network G root width).step s (.send e p) t) :
    transit t e = transit s e ++ [p] := by
  have physical : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) (.send e p) (transit t e) := step.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using physical

private theorem acknowledgment_receiver_current {s t : Config Node Edge} {e : Edge} {tag : Nat} {bit : Bool}
    (valid : InBlock G root epoch old parents s)
    (credit : Integrated.CreditInvariant G root (blockConfig epoch s))
    (step : (network G root width).step s (.receive e ⟨tag,.ack bit⟩) t) :
    (node s (G.target e)).epoch = epoch := by
  by_contra different
  have bounded := valid.epochBound (G.target e)
  have older : (node s (G.target e)).epoch < epoch := by omega
  have outstanding := credit.balanced (G.reverse e)
  have source : G.source (G.reverse e) = G.target e := G.source_reverse e
  have zero : (Integrated.node (blockConfig epoch s) (G.source (G.reverse e))).outstanding (G.reverse e) = 0 := by
    rw [source]
    simp [blockConfig,phaseView,older,reset]
  have wire : Integrated.transit (blockConfig epoch s) e =
      .acknowledgment :: Integrated.transit (blockConfig epoch t) e := by
    change (transit s e).filterMap _ = _ :: (transit t e).filterMap _
    rw [received_packet_head step]
    rfl
  rw [zero] at outstanding
  unfold Integrated.credit at outstanding
  rw [G.reverse_reverse,wire,List.countP_cons] at outstanding
  simp only [Integrated.isAck,ite_true] at outstanding
  omega

private theorem actor_found_step {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (credit : Integrated.CreditInvariant G root (blockConfig epoch s))
    (step : (network G root width).step s a t) (mapped : blockAction a = some label) :
    (blockDiscovery epoch t).seen (actor G a) =
      ((blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t) label).seen
        (actor G a) := by
  have physical := actor_step step
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal i c =>
    change localStep G root width i (node s i) (.internal i c) (node t i) at physical
    cases c with
    | advance | finish => contradiction
    | close | block =>
      cases Option.some.inj mapped
      obtain ⟨_,_,_,_,post⟩ := physical
      by_cases older : (node s i).epoch < epoch <;>
        simp [actor,blockDiscovery,Integrated.Discovery.advance,post,phaseView,reset,older]
  | send e p =>
    change localStep G root width (G.source e) (node s (G.source e)) (.send e p) (node t (G.source e)) at physical
    obtain ⟨tag,body⟩ := p
    cases body with
    | finish => contradiction
    | work job =>
      cases Option.some.inj mapped
      obtain ⟨_,_,_,next,_,post⟩ := physical
      by_cases older : (node s (G.source e)).epoch < epoch <;>
        simp [actor,blockDiscovery,Integrated.Discovery.advance,post,phaseView,reset,older]
    | ack bit =>
      cases Option.some.inj mapped
      obtain ⟨_,_,_,_,next,_,post⟩ := physical
      by_cases older : (node s (G.source e)).epoch < epoch <;>
        simp [actor,blockDiscovery,Integrated.Discovery.advance,post,phaseView,reset,older]
  | receive e p =>
    have tag := (block_receive_current valid step).1
    obtain ⟨k,body⟩ := p
    change k = epoch at tag
    subst k
    change localStep G root width (G.target e) (node s (G.target e))
      (.receive e ⟨epoch,body⟩) (node t (G.target e)) at physical
    let i := G.target e
    have running := valid.running i
    have unfinished := valid.unfinished i
    cases body with
    | finish => contradiction
    | ack bit =>
      cases Option.some.inj mapped
      have same := acknowledgment_receiver_current valid credit step
      have stays : (node t i).epoch = epoch := by
        rw [physical.2]
        simp [receivePacket,running,unfinished,same,i]
      have accepted := project_current_acknowledgment (old := old) (parents := parents)
        physical running unfinished same
      have head : (blockDiscovery epoch s).wire e = bit :: (blockDiscovery epoch t).wire e := by
        change (transit s e).filterMap acknowledgmentBit = bit :: (transit t e).filterMap acknowledgmentBit
        rw [received_packet_head step]
        rfl
      change (phaseView epoch (node t i)).found =
        ((blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t)
          (.receive e .acknowledgment)).seen i
      rw [phase_view_current stays,accepted.1]
      simp only [Integrated.Discovery.advance, i, Function.update_self]
      rw [head]
      change ((node s (G.target e)).found || bit) =
        ((phaseView epoch (node s (G.target e))).found || bit)
      rw [phase_view_current same]
    | work job =>
      cases Option.some.inj mapped
      have allow (older : (node s i).epoch < epoch) :
          i ≠ root ∧ localDrained G i (node s i) := by
        refine ⟨?_,valid.dormant i older⟩
        intro atRoot
        rw [atRoot,valid.rootEpoch] at older
        omega
      have performed : node t i = acceptWork G root width i e job (phaseView epoch (node s i)) := by
        rw [physical.2]
        by_cases same : (node s i).epoch = epoch
        · simp [phase_view_current same,receivePacket,running,unfinished,same,i]
        · have bound := valid.epochBound i
          have older : (node s i).epoch < epoch := by omega
          have admitted := allow older
          simp [receivePacket,running,unfinished,Ne.symm same,phaseView,older,admitted.1,admitted.2,i]
      have atEpoch : (node t i).epoch = epoch := by
        rw [performed]
        exact phase_view_epoch (valid.epochBound i)
      change (phaseView epoch (node t i)).found =
        ((blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t)
          (.receive e (.work job))).seen i
      rw [phase_view_current atEpoch]
      cases job with
      | wake | register =>
        rw [performed]
        simp [acceptWork,Integrated.Discovery.advance,blockDiscovery]
      | search payload =>
        simp only [Integrated.Discovery.advance,i,Function.update_self,blockDiscovery,blockConfig,Integrated.node]
        change (node t i).found = ((phaseView epoch (node s i)).found ||
          ((phaseView epoch (node s i)).core.search.work.distance.isNone &&
            (phaseView epoch (node t i)).core.search.work.distance.isSome))
        rw [phase_view_current atEpoch,performed]
        rfl

private theorem other_found_step {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (step : (network G root width).step s a t) (mapped : blockAction a = some label)
    {i : Node} (other : actor G a ≠ i) :
    (blockDiscovery epoch t).seen i =
      ((blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t) label).seen i := by
  have unchanged := other_endpoint step other
  change (phaseView epoch (node t i)).found = _
  rw [unchanged]
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal j c =>
    cases c with
    | advance | finish => contradiction
    | block | close => cases Option.some.inj mapped; rfl
  | send e p =>
    obtain ⟨tag,body⟩ := p
    cases body with
    | finish => contradiction
    | work | ack => cases Option.some.inj mapped; rfl
  | receive e p =>
    obtain ⟨tag,body⟩ := p
    change G.target e ≠ i at other
    cases body with
    | finish => contradiction
    | ack bit =>
      cases Option.some.inj mapped
      simp [Integrated.Discovery.advance,Function.update_of_ne other.symm,blockDiscovery]
    | work job =>
      cases Option.some.inj mapped
      cases job <;> simp [Integrated.Discovery.advance,Function.update_of_ne other.symm,blockDiscovery]

private theorem physical_bits_project {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (step : (network G root width).step s a t) (mapped : blockAction a = some label) (e : Edge) :
    (blockDiscovery epoch t).wire e =
      ((blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t) label).wire e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (transit s e) a (transit t e) := step.2 (.inr e)
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop | respond => contradiction
  | internal i c =>
    have unchanged : transit t e = transit s e := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port] using part
    cases c with
    | advance | finish => contradiction
    | block | close =>
      cases Option.some.inj mapped
      simp [Integrated.Discovery.advance,blockDiscovery,unchanged]
  | send d p =>
    obtain ⟨tag,body⟩ := p
    by_cases same : d = e
    · subst d
      have appended := appended_packet step
      cases body with
      | finish => contradiction
      | work job =>
        cases Option.some.inj mapped
        simp [Integrated.Discovery.advance,blockDiscovery,appended,acknowledgmentBit]
      | ack bit =>
        have active := block_send_current valid step (by simp)
        have physical : localStep G root width (G.source e) (node s (G.source e))
            (.send e ⟨tag,.ack bit⟩) (node t (G.source e)) := actor_step step
        have fromEpoch : (node s (G.source e)).epoch = epoch := physical.2.1.symm.trans active
        have carries : bit = (node s (G.source e)).found := physical.2.2.2.1
        cases Option.some.inj mapped
        simp [Integrated.Discovery.advance,blockDiscovery,appended,acknowledgmentBit,
          phase_view_current fromEpoch,carries]
    · have unchanged : transit t e = transit s e := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      cases body with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj mapped
        simp [Integrated.Discovery.advance,Function.update_of_ne (Ne.symm same),blockDiscovery,unchanged]
  | receive d p =>
    obtain ⟨tag,body⟩ := p
    by_cases same : d = e
    · subst d
      have removed := received_packet_head step
      cases body with
      | finish => contradiction
      | ack bit =>
        cases Option.some.inj mapped
        simp [Integrated.Discovery.advance,blockDiscovery,removed,acknowledgmentBit]
      | work job =>
        cases Option.some.inj mapped
        cases job <;> simp [Integrated.Discovery.advance,blockDiscovery,removed,List.filterMap_cons,acknowledgmentBit]
    · have unchanged : transit t e = transit s e := by
        simpa [Participates,LabeledFIFO.channel,PointToPoint.port,same] using part
      cases body with
      | finish => contradiction
      | ack =>
        cases Option.some.inj mapped
        simp [Integrated.Discovery.advance,Function.update_of_ne (Ne.symm same),blockDiscovery,unchanged]
      | work job =>
        cases Option.some.inj mapped
        cases job <;> simp [Integrated.Discovery.advance,blockDiscovery,unchanged]

omit [DecidableEq Node] [DecidableEq Edge] in
theorem discovery_ext {x y : Integrated.Discovery Node Edge}
    (seen : x.seen = y.seen) (wire : x.wire = y.wire) : x = y := by
  cases x
  cases y
  simp_all

/-- The physical acknowledgment queues and endpoint latches implement the
deterministic discovery annotation of the erased block. -/
theorem phase_discovery_step {s t : Config Node Edge} {a : Act Node Edge} {label : Integrated.Act Node Edge}
    (valid : InBlock G root epoch old parents s)
    (credit : Integrated.CreditInvariant G root (blockConfig epoch s))
    (move : (network G root width).step s a t) (mapped : blockAction a = some label) :
    blockDiscovery epoch t =
      (blockDiscovery epoch s).advance G (blockConfig epoch s) (blockConfig epoch t) label := by
  apply discovery_ext
  · funext i
    by_cases here : actor G a = i
    · subst i
      exact actor_found_step valid credit move mapped
    · exact other_found_step move mapped here
  · funext e
    exact physical_bits_project valid move mapped e


end DistributedAlgorithms.HybridBFS.Epochs

