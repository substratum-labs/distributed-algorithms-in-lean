import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorAccounting
import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorProjection
import DistributedAlgorithms.IOA.AsyncBellmanFordQuiescence

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

private def localReserve (root i : Node) (s : Local Edge) : Nat :=
  2*(∑ e, s.acknowledgments e) + (if s.engagesVia.isSome then 3 else 0) +
    (if i = root ∧ s.reported = false then 1 else 0)

private def localCharge : Act Node Edge → Nat
  | .send _ .acknowledgment => 2
  | .internal _ _ | .respond _ _ => 1
  | _ => 0

private def localGrant : Act Node Edge → Nat
  | .receive _ (.work _) => 3
  | _ => 0

private def linkCharge : Act Node Edge → Nat
  | .receive _ .acknowledgment => 1
  | _ => 0

private def linkGrant : Act Node Edge → Nat
  | .send _ .acknowledgment => 1
  | _ => 0

private theorem sum_change (f g : Edge → Nat) (e : Edge) (other : ∀ d, d ≠ e → f d = g d) :
    (∑ d, f d)+g e = (∑ d, g d)+f e := by
  classical
  let others := (Finset.univ : Finset Edge).erase e
  have outside : others.sum f = others.sum g := by
    apply Finset.sum_congr rfl
    intro d md
    exact other d (Finset.mem_erase.mp md).1
  have left : others.sum f + f e = ∑ d, f d := Finset.sum_erase_add _ _ (Finset.mem_univ e)
  have right : others.sum g + g e = ∑ d, g d := Finset.sum_erase_add _ _ (Finset.mem_univ e)
  omega

private theorem updated_sum (f : Edge → Nat) (e : Edge) (x : Nat) :
    (∑ d, Function.update f e x d)+f e = (∑ d, f d)+x := by
  have eq := sum_change (Function.update f e x) f e (fun d h => Function.update_of_ne h x f)
  rwa [Function.update_self] at eq

omit [Fintype Node] in
private theorem local_reserve_step {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root w i s a t) :
    localReserve root i t + localCharge a ≤ localReserve root i s + localGrant a := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := step
    simp [post,localReserve,localCharge,localGrant]
  | respond j x =>
    cases x
    obtain ⟨_,here,_,_,fresh,post⟩ := step
    simp [post,here,fresh,localReserve,localCharge,localGrant]
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,e,parent,post⟩ := step
    have sum := updated_sum s.acknowledgments (G.reverse e) (s.acknowledgments (G.reverse e)+1)
    simp only [post,returnToParent,localReserve,parent,Option.isSome_some,Option.isSome_none,
      ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,localCharge,localGrant]
    omega
  | send e frame =>
    cases frame with
    | work m =>
      obtain ⟨_,_,_,tail,_,post⟩ := step
      simp [post,localReserve,localCharge,localGrant]
    | acknowledgment =>
      obtain ⟨_,_,positive,post⟩ := step
      have sum := updated_sum s.acknowledgments e (s.acknowledgments e-1)
      simp only [post,ackSent,localReserve,localCharge,localGrant,Nat.add_zero]
      omega
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,post⟩ := step
      simp [post,ackReceived,localReserve,localCharge,localGrant]
    | work m =>
      obtain ⟨_,post⟩ := step
      simp only [post,workReceived,localCharge,localGrant,Nat.add_zero]
      by_cases stopped : s.work.stopped = true
      · rw [ite_eq_left stopped]
        exact Nat.le_add_right ..
      · rw [ite_eq_right stopped]
        by_cases active : i = root ∨ s.engagesVia.isSome
        · rw [ite_eq_left active]
          have sum := updated_sum s.acknowledgments (G.reverse e) (s.acknowledgments (G.reverse e)+1)
          simp only [localReserve]
          omega
        · rw [ite_eq_right active]
          simp only [localReserve,Option.isSome_some,ite_true]
          omega

private def linkReserve (s : Config Node Edge) : Nat := ∑ e, (transit s e).countP isAck

private def endpointReserve (root : Node) (s : Config Node Edge) : Nat :=
  ∑ i, localReserve root i (localAt s i)

private def reserve (root : Node) (s : Config Node Edge) : Nat := endpointReserve root s + linkReserve s

private theorem sum_marker {I : Type} [Fintype I] [DecidableEq I] (i : I) (k : Nat) :
    (∑ j, if j = i then k else 0) = k := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

private theorem endpoint_bound {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) :
    endpointReserve root t + localCharge a ≤ endpointReserve root s + localGrant a := by
  let i := actor G a
  have point (j : Node) :
      localReserve root j (localAt t j) + (if j = i then localCharge a else 0) ≤
        localReserve root j (localAt s j) + (if j = i then localGrant a else 0) := by
    by_cases here : j = i
    · subst j
      simpa using local_reserve_step (actor_step move)
    · simp [other_endpoint move (Ne.symm here),here]
  unfold endpointReserve
  rw [← sum_marker i (localCharge a),← sum_marker i (localGrant a),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => point j)

private def channelOf : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

omit [Fintype Node] [Fintype Edge] in
private theorem other_fifo {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root w).step s a t) (other : channelOf a ≠ some e) :
    transit t e = transit s e := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)) (transit s e) a (transit t e) :=
    move.2 (.inr e)
  cases a <;> simp_all [channelOf,Participates,PointToPoint.fifo,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

omit [Fintype Node] in
private theorem link_balance {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) :
    linkReserve t + linkCharge a = linkReserve s + linkGrant a := by
  cases a with
  | send e frame =>
    have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)) (transit s e) (.send e frame) (transit t e) :=
      move.2 (.inr e)
    have append : transit t e = transit s e ++ [frame] := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
    have eq := sum_change (fun i => (transit t i).countP isAck) (fun i => (transit s i).countP isAck) e
      (fun d h => by rw [other_fifo move (by simp [channelOf,Ne.symm h])])
    rw [append,List.countP_append] at eq
    unfold linkReserve
    cases frame <;> simp [linkCharge,linkGrant,isAck] at eq ⊢ <;> omega
  | receive e frame =>
    have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)) (transit s e) (.receive e frame) (transit t e) :=
      move.2 (.inr e)
    have remove : transit s e = frame::transit t e := by
      simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
    have eq := sum_change (fun i => (transit t i).countP isAck) (fun i => (transit s i).countP isAck) e
      (fun d h => by rw [other_fifo move (by simp [channelOf,Ne.symm h])])
    rw [remove,List.countP_cons] at eq
    unfold linkReserve
    cases frame <;> simp [linkCharge,linkGrant,isAck] at eq ⊢ <;> omega
  | _ =>
    simp only [linkCharge,linkGrant,Nat.add_zero,linkReserve]
    exact Finset.sum_congr rfl (fun e _ => congrArg (List.countP isAck) (other_fifo move (by simp [channelOf])))

private theorem reserve_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) (notStop : ∀ i, a ≠ .stop i) :
    reserve root t+1 ≤ reserve root s + if (workAction a).isSome then 4 else 0 := by
  have p := endpoint_bound move
  have q := link_balance move
  unfold reserve
  cases a with
  | invoke _ x => exact x.elim
  | stop i => exact (notStop i rfl).elim
  | internal | respond =>
    simp [localCharge,localGrant,linkCharge,linkGrant,workAction] at p q ⊢
    omega
  | send d frame | receive d frame =>
    cases frame <;> simp [localCharge,localGrant,linkCharge,linkGrant,workAction] at p q ⊢ <;> omega

private theorem start_reserve {s : Config Node Edge} (initial : (network G root w).initial s) :
    reserve root s = 1 := by
  have endpoint (i : Node) : localAt s i = start G root i := initial (.inl i)
  have link (e : Edge) : transit s e = [] := initial (.inr e)
  simp only [reserve,endpointReserve,linkReserve,endpoint,link,start,localReserve,
    Finset.sum_const_zero,Nat.mul_zero,Option.isSome_none,Bool.false_eq_true,ite_false,Nat.zero_add,
    and_true,List.countP_nil,Nat.add_zero]
  exact sum_marker root 1

private theorem execution_reserve {s t : Config Node Edge} {labels : List (Act Node Edge)}
    (run : Execution (network G root w) s labels t) (clean : ∀ i, .stop i ∉ labels) :
    labels.length + reserve root t ≤ reserve root s + 4*(labels.filterMap workAction).length := by
  induction run with
  | nil => simp
  | @cons s u t a tail move _ ih =>
    have safe : ∀ i, .stop i ∉ tail := fun i hit => clean i (List.mem_cons_of_mem _ hit)
    have progress := reserve_step move (fun i eq => clean i (eq ▸ List.mem_cons_self))
    have rest := ih safe
    cases mapped : workAction a <;> simp [mapped] at progress ⊢ <;> omega

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge] in
private theorem projection_stop_free {labels : List (Act Node Edge)}
    (clean : ∀ i, .stop i ∉ labels) :
    ∀ i, (.stop i : AsyncBellmanFord.Act Node Edge) ∉ labels.filterMap workAction := by
  intro i hit
  obtain ⟨a,member,projects⟩ := List.mem_filterMap.mp hit
  cases a with
  | invoke _ x => exact x.elim
  | internal | respond => simp [workAction] at projects
  | stop j =>
    have eq : (.stop j : AsyncBellmanFord.Act Node Edge) = .stop i := Option.some.inj projects
    exact clean i ((PointToPoint.Action.stop.inj eq) ▸ member)
  | send e frame | receive e frame =>
    cases frame <;> simp [workAction] at projects

/-- At most four detector events per underlying work event, plus one
initial credit for the root report, suffice to account for every event. -/
theorem event_count_le_four_work_events_plus_one {s t : Config Node Edge} {labels : List (Act Node Edge)}
    (initial : (network G root w).initial s)
    (run : Execution (network G root w) s labels t) (clean : ∀ i, .stop i ∉ labels) :
    labels.length ≤ 1+4*(labels.filterMap workAction).length := by
  have charge := execution_reserve run clean
  rw [start_reserve initial] at charge
  omega

/-- Control traffic and detachments spend finite reserves earned by work
events. A single additional unit pays for the root report. -/
theorem finite_detector_event_bound (G : Wiring Node Edge) (root : Node) (w : Weights G) :
    ∃ cap, ∀ s t labels, (network G root w).initial s →
      Execution (network G root w) s labels t → (∀ i, .stop i ∉ labels) → labels.length ≤ cap := by
  obtain ⟨baseCap,baseBound⟩ := AsyncBellmanFord.finite_stop_free_event_bound G root w
  refine ⟨1+4*baseCap,?_⟩
  intro s t labels initial run clean
  have base := baseBound _ _ _ (initial_projects initial) (finite_execution_projects run) (projection_stop_free clean)
  have charge := event_count_le_four_work_events_plus_one initial run clean
  omega

end DistributedAlgorithms.AsyncBellmanFord.Detector
