import DistributedAlgorithms.IOA.AsyncGHSStableControl
import DistributedAlgorithms.IOA.AsyncGHSTrafficView

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
variable [Countable Node] [Countable Port]

/-- A packet present on a physical wire is eventually received in a
weakly fair execution. -/
theorem fair_wire_packet_eventually_received (fair : r.IsFairExecution (tasks G))
    {n p packet} (inWire : packet ∈ wirePackets (r.stateAt n) p) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.receive p packet,t) := by
  let channel : Automaton (List Packet) (Action Node Port) := PointToPoint.fifo p
  let link := PointToPoint.linkPath r p
  let decode : Action Node Port → Option (SerialFIFO.Port × Packet) := PointToPoint.port p
  have linkFair := PointToPoint.link_fair (endpoints G) (processTasks G) r p fair
  have serial := LabeledFIFO.portPath_fairExecution linkFair
  have localStep {s a t} (event : (network G).step s a t) :
      Participates channel (s (.inr p)) a (t (.inr p)) := event.2 (.inr p)
  have location : link.stateAt (r.localCount channel n) = wirePackets (r.stateAt n) p :=
    Path.project_stateAt (coord := fun s : Config Node Port => s (.inr p)) fair.1.2 localStep n
  obtain ⟨k,position⟩ := List.mem_iff_getElem?.mp inWire
  have inSerial : ((LabeledFIFO.portPath decode link).stateAt (r.localCount channel n))[k]? =
      some packet := by
    rw [LabeledFIFO.portPath_stateAt,location]
    exact position
  obtain ⟨q,u,after,received,_⟩ := ReliableFIFO.queued_eventually_received serial.1.2 serial.2 inSerial
  obtain ⟨label,event,decoded⟩ := (LabeledFIFO.decode_event_iff linkFair.1.2).1 received
  have labelEq : label = .receive p packet := by
    cases label <;> simp_all [PointToPoint.port]
  obtain ⟨j,t,actual,present,index,_⟩ :=
    (r.project_event_iff channel (fun s : Config Node Port => s (.inr p)) ..).1 event
  refine ⟨j,?_,t,labelEq ▸ actual⟩
  by_contra! earlier
  have next : r.localCount channel (j+1) = r.localCount channel j + 1 := by
    simp [Path.localCount,Word.rank,actual,present]
  have monotone : r.localCount channel (j+1) ≤ r.localCount channel n :=
    Word.rank_mono _ (Nat.succ_le_of_lt earlier)
  omega

omit [Countable Node] [Countable Port] in
/-- A packet class whose physical sends are bounded has bounded
physical receives, with exact FIFO matching even on repeated payloads. -/
theorem bounded_packet_receives (run : r.IsExecution (network G))
    (tracked : Port → Packet → Prop) {b : Nat}
    (sendBound : ∀ n p m t, tracked p m → r.events.get? n = some (.send p m,t) → n < b) :
    ∃ cutoff, ∀ n p m t, tracked p m → r.events.get? n = some (.receive p m,t) → n < cutoff := by
  classical
  let delivery := {n : Nat | ∃ p m t, tracked p m ∧ r.events.get? n = some (.receive p m,t)}
  have origins (n : delivery) : ∃ s, ∃ p m t u, tracked p m ∧
      r.events.get? n.val = some (.receive p m,t) ∧
      r.events.get? s = some (.send p m,u) ∧ WireOccurrenceMatch r p s n.val := by
    obtain ⟨p,m,t,mark,hit⟩ := n.property
    obtain ⟨s,_,u,sent,rank⟩ := receive_has_wire_occurrence run hit
    exact ⟨s,p,m,t,u,mark,hit,sent,rank⟩
  let pick (n : delivery) : Fin b := ⟨(origins n).choose, by
    obtain ⟨p,m,t,u,mark,_,sent,_⟩ := (origins n).choose_spec
    exact sendBound _ _ _ _ mark sent⟩
  have injective : Function.Injective pick := by
    intro j k same
    have sentSame := congrArg Fin.val same
    change (origins j).choose = (origins k).choose at sentSame
    obtain ⟨p,m,t,u,_,first,sent,rank⟩ := (origins j).choose_spec
    obtain ⟨q,msg,v,w,_,second,sent',rank'⟩ := (origins k).choose_spec
    have equal := Option.some.inj (sent.symm.trans (sentSame ▸ sent'))
    have portEq := (PointToPoint.Action.send.inj (Prod.mk.inj equal).1).1
    subst q
    apply Subtype.ext
    rcases lt_trichotomy j.val k.val with earlier | eq | later
    · exact (wire_occurrence_send_ne_of_receive_lt earlier first rank rank' sentSame).elim
    · exact eq
    · exact (wire_occurrence_send_ne_of_receive_lt later second rank' rank sentSame.symm).elim
  let finite : Finite delivery := Finite.of_injective pick injective
  obtain ⟨last,upper⟩ := (Set.toFinite delivery).bddAbove
  exact ⟨last+1,fun n p m t tracked hit => Nat.lt_succ_of_le (upper ⟨p,m,t,tracked,hit⟩)⟩

/-- Packets that create or announce fragment connections. -/
def FragmentControl : Packet → Prop
  | .connect _ | .initiate .. => True
  | _ => False

/-- Every physical FIFO is eventually clear of Connect and Initiate
traffic in a stop-free weakly fair run with a Branch forest. -/
theorem forest_control_links_eventually_clear [Finite Node] [Finite Port]
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ b, (∀ n ≥ b, ∀ p m t, FragmentControl m → r.events.get? n ≠ some (.send p m,t)) ∧
      (∀ n ≥ b, ∀ p m t, FragmentControl m → r.events.get? n ≠ some (.receive p m,t)) ∧
      (∀ n ≥ b, ∀ p m, FragmentControl m → m ∉ wirePackets (r.stateAt n) p) := by
  obtain ⟨sendCut,connects,initiates,_,_⟩ :=
    stable_control_suffix_of_branch_forest W fair live onePort forest
  have bounded : ∀ n p m t, FragmentControl m → r.events.get? n = some (.send p m,t) → n < sendCut := by
    intro n p m t mark sent
    by_contra! later
    cases m with
    | connect l => exact connects n later p l t sent
    | initiate l f mode => exact initiates n later ⟨p,l,f,mode,t,sent⟩
    | test | accept | reject | report | changeRoot => exact mark.elim
  obtain ⟨receiveCut,receives⟩ := bounded_packet_receives fair.1 (fun _ => FragmentControl) bounded
  let b := max sendCut receiveCut
  have sendBound : sendCut ≤ b := le_max_left _ _
  have receiveBound : receiveCut ≤ b := le_max_right _ _
  refine ⟨b,fun n after p m t mark sent => (bounded n p m t mark sent).not_ge (sendBound.trans after),
    fun n after p m t mark received => (receives n p m t mark received).not_ge (receiveBound.trans after),?_⟩
  intro n after p m mark pending
  obtain ⟨j,later,t,received⟩ := fair_wire_packet_eventually_received fair pending
  exact (receives j p m t mark received).not_ge (receiveBound.trans (after.trans later))


end DistributedAlgorithms.GHS.Protocol

