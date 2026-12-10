import DistributedAlgorithms.IOA.AsyncBroadcastAckCoverage
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

abbrev queue (s : Config Node Edge) (e : Edge) : List Packet := s (.inr e)

private def Paired (G : Wiring Node Edge) (l : Local Edge) : Prop :=
  ∀ e, l.refusals e = true → l.heard (G.reverse e) = true

private theorem paired_step {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (old : Paired G s) (step : localStep G root (input i) i s a t) : Paired G t := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2]; exact old
  | respond => rw [step.2.2.2.2.2.2]; exact old
  | send e m =>
    cases m with
    | search _ => rw [step.2.2.2.2]; exact old
    | answer ans =>
      cases ans with
      | childComplete _ => rw [step.2.2.2.2.2.2.2]; exact old
      | nonChild =>
        rw [step.2.2.2]
        intro p set
        have off : p ≠ e := by intro same; subst p; simp at set
        exact old _ (by simpa [Function.update_of_ne off] using set)
  | receive d m =>
    cases m with
    | answer reply =>
      rw [step.2,answerReceived]
      split <;> exact old
    | search payload =>
      rw [step.2,searchReceived]
      split
      · exact old
      · dsimp only
        split
        · intro e flag
          by_cases back : G.reverse e = d
          · simp [back]
          · simpa [Function.update_of_ne back] using old e flag
        · intro e flag
          by_cases same : e = G.reverse d
          · subst e
            simp [G.reverse_reverse]
          · have different : G.reverse e ≠ d := by
              intro sameRev
              apply same
              rw [← sameRev,G.reverse_reverse]
            simpa [Function.update_of_ne different] using
              old e (by simpa [Function.update_of_ne same] using flag)

private theorem paired (run : r.IsExecution (network G root value input)) (k : Nat) :
    ∀ i, Paired G (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    intro i e flag
    have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    rw [start] at flag
    contradiction
  | succ k ih =>
    intro i
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih i
    | some record =>
      obtain ⟨a,t⟩ := record
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases same : owner G a = i
      · subst i
        exact paired_step (ih _) (owner_step move)
      · rw [other_node move same]
        exact ih i

theorem refusal_has_heard (run : r.IsExecution (network G root value input))
    (k : Nat) (i : Node) (e : Edge) (pending : (node (r.stateAt k) i).refusals e = true) :
    (node (r.stateAt k) i).heard (G.reverse e) = true :=
  paired run k i e pending

private def ports (G : Wiring Node Edge) (i : Node) : Finset Edge :=
  Finset.univ.filter fun e => G.source e = i

private def edgeWork (G : Wiring Node Edge) (l : Local Edge) (e : Edge) : Nat :=
  (l.sent e).toNat + (l.heard (G.reverse e) && !l.refusals e).toNat

private def atNode (G : Wiring Node Edge) (i : Node) (l : Local Edge) : Nat :=
  l.completed.toNat + (ports G i).sum (edgeWork G l)

private def charge : Act Node Edge → Nat
  | .send .. | .respond .. => 1
  | _ => 0

private theorem sum_bump {I : Type} [DecidableEq I] {domain : Finset I} {f g : I → Nat}
    {hit : I} (member : hit ∈ domain) (increase : f hit = g hit+1)
    (rest : ∀ i ∈ domain, i ≠ hit → f i = g i) :
    domain.sum f = domain.sum g+1 := by
  have point (j) (here : j ∈ domain) : f j = g j + if j = hit then 1 else 0 := by
    by_cases same : j = hit
    · subst j; simpa using increase
    · simpa [same] using rest j here same
  rw [Finset.sum_congr rfl point,Finset.sum_add_distrib]
  have one : domain.sum (fun j => if j = hit then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single hit]
    · simp
    · intro j _ different
      simp [different]
    · intro absent
      exact (absent member).elim
  rw [one]

private theorem sum_marker {I : Type} [DecidableEq I] [Fintype I] (marked : I) (n : Nat) :
    (∑ j, if j = marked then n else 0) = n := by
  rw [Finset.sum_eq_single marked]
  · simp
  · intro j _ off
    simp [off]
  · simp

private theorem atNode_step {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (ok : Paired G s) (step : localStep G root (input i) i s a t) :
    atNode G i s + charge a ≤ atNode G i t := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2]; exact le_rfl
  | respond j result =>
    rw [step.2.2.2.2.2.2]
    have notYet := step.2.2.2.1
    simp [atNode,edgeWork,charge,notYet,Bool.toNat,Nat.add_comm]
    exact le_rfl
  | send e m =>
    cases m with
    | search payload =>
      have src : G.source e = i := (Finset.mem_filter.mp step.1).2.1
      have notSent := step.2.2.2.1
      rw [step.2.2.2.2]
      have bump : (ports G i).sum
          (edgeWork G {s with sent := (Function.update s.sent e true)}) =
          (ports G i).sum (edgeWork G s)+1 := by
        apply sum_bump (hit := e) (by simp [ports,src])
        · simp [edgeWork,notSent,Bool.toNat,Nat.add_comm]
        · intro d _ off
          simp [edgeWork,Function.update_of_ne off]
      simp [atNode,charge,bump,Nat.add_assoc]
    | answer reply =>
      cases reply with
      | childComplete result =>
        rw [step.2.2.2.2.2.2.2]
        have notYet := step.2.2.2.1
        simp [atNode,edgeWork,charge,notYet,Bool.toNat,Nat.add_comm]
        exact le_rfl
      | nonChild =>
        have src := step.1
        have pending := step.2.2.1
        have heard := ok e pending
        rw [step.2.2.2]
        have bump : (ports G i).sum
            (edgeWork G {s with refusals := (Function.update s.refusals e false)}) =
            (ports G i).sum (edgeWork G s)+1 := by
          apply sum_bump (hit := e) (by simp [ports,src])
          · simp [edgeWork,pending,heard,Bool.toNat]
          · intro d _ off
            simp [edgeWork,Function.update_of_ne off]
        simp [atNode,charge,bump,Nat.add_assoc]
  | receive d m =>
    cases m with
    | answer reply =>
      rw [step.2,answerReceived]
      split <;> exact le_rfl
    | search payload =>
      rw [step.2,searchReceived]
      split
      · exact le_rfl
      · rename_i openPort
        have heardFalse : s.heard d = false := by
          cases heard : s.heard d
          · rfl
          · exact (openPort (by simp [heard])).elim
        dsimp only
        have keep1 :
            (ports G i).sum (edgeWork G s) ≤
              (ports G i).sum (edgeWork G {s with heard := (Function.update s.heard d true), payload := some payload,parent := some d}) := by
          apply Finset.sum_le_sum
          intro e _
          by_cases same : G.reverse e = d
          · simp [edgeWork,same,heardFalse]
          · simp [edgeWork,Function.update_of_ne same]
        have keep2 :
            (ports G i).sum (edgeWork G s) ≤
              (ports G i).sum (edgeWork G {s with heard := (Function.update s.heard d true), refusals := (Function.update s.refusals (G.reverse d) true)}) := by
          apply Finset.sum_le_sum
          intro e _
          by_cases same : e = G.reverse d
          · subst e
            simp [edgeWork,G.reverse_reverse,heardFalse]
          · have far : G.reverse e ≠ d := by
              intro eq; apply same; rw [← eq,G.reverse_reverse]
            simp [edgeWork,Function.update_of_ne same,Function.update_of_ne far]
        split
        · exact Nat.add_le_add_left keep1 _
        · exact Nat.add_le_add_left keep2 _

section Finite

variable [Fintype Node]

private def work (G : Wiring Node Edge) (s : Config Node Edge) : Nat :=
  ∑ i, atNode G i (node s i)

private theorem work_step {s t : Config Node Edge} {a : Act Node Edge}
    (ok : ∀ i, Paired G (node s i)) (move : (network G root value input).step s a t) :
    work G s + charge a ≤ work G t := by
  classical
  let i := owner G a
  have bump := sum_marker i (charge a)
  have point (j : Node) :
      atNode G j (node s j) + (if j = i then charge a else 0) ≤ atNode G j (node t j) := by
    by_cases same : j = i
    · subst j
      simpa using atNode_step (ok i) (owner_step move)
    · rw [other_node move (Ne.symm same)]
      simp [same]
  unfold work
  rw [← bump,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _ => point j)

omit [DecidableEq Edge] in
private theorem work_bound (G : Wiring Node Edge) (s : Config Node Edge) :
    work G s ≤ Fintype.card Node + 2*Fintype.card Edge := by
  classical
  have exchange : (∑ i, (ports G i).sum (edgeWork G (node s i))) =
      ∑ e, edgeWork G (node s (G.source e)) e := by
    simp only [ports,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (G.source e)]
    · simp
    · intro j _ different
      simp [Ne.symm different]
    · simp
  unfold work atNode
  rw [Finset.sum_add_distrib,exchange]
  have localFinish : (∑ i, (node s i).completed.toNat) ≤ Fintype.card Node := by
    calc
      _ ≤ ∑ _ : Node, (1 : Nat) := Finset.sum_le_sum (fun i _ => by cases (node s i).completed <;> decide)
      _ = _ := by simp
  have portsBound : (∑ e, edgeWork G (node s (G.source e)) e) ≤ 2*Fintype.card Edge := by
    calc
      _ ≤ ∑ _ : Edge, (2 : Nat) := by
        apply Finset.sum_le_sum
        intro e _
        unfold edgeWork
        cases (node s (G.source e)).sent e <;>
          cases ((node s (G.source e)).heard (G.reverse e) && !(node s (G.source e)).refusals e) <;> decide
      _ = _ := by simp [Nat.mul_comm]
  omega

/-- Search and answer sends are counted in the actual execution. Sent
search bits, discharged refusal bits, and completion latches bound the
total, even on prefixes with stops. -/
theorem sends_le_linear (run : r.IsExecution (network G root value input)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Node + 2*Fintype.card Edge := by
  apply le_trans _ (work_bound G (r.stateAt k))
  induction k with
  | zero => simp [PointToPoint.sendCount,Word.count,Word.rank]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have grows := work_step (paired run k) (run.2 _ _ _ hit)
      rw [Path.poststate hit]
      cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit] at ih ⊢ <;>
        simp [charge] at grows <;> omega

def packetEdge : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

omit [Fintype Node] in
theorem queue_unchanged {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root value input).step s a t) (off : packetEdge a ≠ some e) :
    queue t e = queue s e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) a (queue t e) := move.2 (.inr e)
  cases a <;> simp_all [packetEdge,Participates,PointToPoint.fifo,
    LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

omit [Fintype Node] in
theorem queue_sent {s t : Config Node Edge} {e : Edge} {m : Packet}
    (move : (network G root value input).step s (.send e m) t) :
    queue t e = queue s e ++ [m] := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) (.send e m) (queue t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel]
    using h

omit [Fintype Node] in
theorem queue_received {s t : Config Node Edge} {e : Edge} {m : Packet}
    (move : (network G root value input).step s (.receive e m) t) :
    queue s e = m :: queue t e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) (.receive e m) (queue t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel]
    using h

private def inFlight (s : Config Node Edge) : Nat :=
  ∑ e, (queue s e).length

private def sentWeight : Act Node Edge → Nat
  | .send .. => 1
  | _ => 0

private def receiveWeight : Act Node Edge → Nat
  | .receive .. => 1
  | _ => 0

omit [Fintype Node] in
private theorem in_flight_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root value input).step s a t) :
    inFlight t + receiveWeight a = inFlight s + sentWeight a := by
  cases a with
  | send e m =>
    simp only [receiveWeight,sentWeight,Nat.add_zero,inFlight]
    apply sum_bump (hit := e) (Finset.mem_univ _)
    · rw [queue_sent move,List.length_append]; rfl
    · intro d _ off
      rw [queue_unchanged move (by simpa [packetEdge,eq_comm] using off)]
  | receive e m =>
    simp only [receiveWeight,sentWeight,Nat.add_zero,inFlight]
    symm
    apply sum_bump (hit := e) (Finset.mem_univ _)
    · rw [queue_received move,List.length_cons]
    · intro d _ off
      rw [queue_unchanged move (by simpa [packetEdge,eq_comm] using off)]
  | _ =>
    simp only [receiveWeight,sentWeight,Nat.add_zero,inFlight]
    exact Finset.sum_congr rfl (fun e _ => congrArg List.length (queue_unchanged move (by simp [packetEdge])))

private def actualEvents (r : Path (Config Node Edge) (Act Node Edge)) : Nat → Nat :=
  Word.rank (fun k => (r.events.get? k).isSome)

private theorem actual_event_budget (run : r.IsExecution (network G root value input))
    (live : NoStops r) (k : Nat) :
    actualEvents r k + inFlight (r.stateAt k) ≤ 2*work G (r.stateAt k) := by
  induction k with
  | zero =>
    have start (e : Edge) : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [actualEvents,Word.rank,inFlight,start]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [actualEvents,Word.rank,Path.stateAt,hit] using ih
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have move := run.2 _ _ _ hit
      have grows := work_step (paired run k) move
      have inTransit := in_flight_step move
      have counted : actualEvents r (k+1) = actualEvents r k+1 := by
        simp [actualEvents,Word.rank,hit]
      rw [counted,Path.poststate hit]
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop i => exact (live k i t hit).elim
      | send | receive | respond => simp [charge,sentWeight,receiveWeight] at grows inTransit; omega

/-- A stop-free execution has finitely many actual events. Each send
consumes a recorded send allowance and each receive removes an actual
queued message. -/
theorem eventually_no_events (run : r.IsExecution (network G root value input)) (live : NoStops r) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  classical
  let count := actualEvents r
  let reached (v : Nat) := ∃ k, count k = v
  let cap := 2*(Fintype.card Node+2*Fintype.card Edge)
  have bound (k : Nat) : count k ≤ cap := by
    have b := actual_event_budget run live k
    have w := work_bound G (r.stateAt k)
    dsimp [count,cap]
    omega
  obtain ⟨k,maximal⟩ := Nat.findGreatest_spec (P := reached) (bound 0) ⟨0,rfl⟩
  refine ⟨k,?_⟩
  intro j later
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    have mono : count k ≤ count j := Word.rank_mono _ later
    have grows : count (j+1) = count j+1 := by simp [count,actualEvents,Word.rank,hit]
    have highest : count (j+1) ≤ count k := by
      rw [maximal]
      exact Nat.le_findGreatest (P := reached) (bound (j+1)) ⟨_,rfl⟩
    omega

variable [Countable Node] [Countable Edge]

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] [Fintype Node] [Countable Node] [Countable Edge] in
theorem state_stays {k j : Nat} (cut : ∀ n ≥ k, r.events.get? n = none) (later : k ≤ j) :
    r.stateAt j = r.stateAt k := by
  induction later with
  | refl => rfl
  | @step n le prior => simp [Path.stateAt,cut n le,prior]

/-- Fairness turns a finite event bound into a quiescent actual state. -/
theorem eventually_quiescent (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ task, ¬ (tasks G root value input).Enabled task (r.stateAt k) := by
  obtain ⟨k,cut⟩ := eventually_no_events fair.1 live
  refine ⟨k,cut,?_⟩
  intro task enabled
  rcases fair.2 task with occurs | disabled
  · obtain ⟨j,later,a,t,hit,_⟩ := occurs k
    rw [cut j later] at hit
    contradiction
  · obtain ⟨j,later,off⟩ := disabled k
    rw [state_stays cut later] at off
    exact off enabled


end Finite

end DistributedAlgorithms.AsyncBroadcastAck
