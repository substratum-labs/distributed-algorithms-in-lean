import DistributedAlgorithms.IOA.AsyncBellmanFordConcreteSteps
import DistributedAlgorithms.IOA.AsyncBellmanFordBFS

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def trafficPort : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem channel_unchanged {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G root w).step s a t) (off : trafficPort a ≠ some e) :
    inTransit t e = inTransit s e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List ℝ≥0) (Act Node Edge))
      (inTransit s e) a (inTransit t e) := move.2 (.inr e)
  cases a <;> simp_all [trafficPort,Participates,PointToPoint.fifo,
    LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

theorem sent_appends {s t : Config Node Edge} {e : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.send e m) t) :
    inTransit t e = inTransit s e ++ [m] := by
  have h : Participates (PointToPoint.fifo e : Automaton (List ℝ≥0) (Act Node Edge))
      (inTransit s e) (.send e m) (inTransit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

theorem received_removes {s t : Config Node Edge} {e : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.receive e m) t) :
    inTransit s e = m :: inTransit t e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List ℝ≥0) (Act Node Edge))
      (inTransit s e) (.receive e m) (inTransit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

variable [Fintype Edge]

private def totalTransit (s : Config Node Edge) : Nat := ∑ e, (inTransit s e).length

private theorem sum_added (f g : Edge → Nat) (e : Edge)
    (changed : f e = g e+1) (others : ∀ d, d ≠ e → f d = g d) :
    (∑ d, f d) = (∑ d, g d)+1 := by
  classical
  have point (d : Edge) : f d = g d + if d = e then 1 else 0 := by
    by_cases same : d = e
    · subst d
      simpa using changed
    · simp [others d same,same]
  have one : (∑ d : Edge, if d = e then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro d _ off
      simp [off]
    · simp
  simp only [point,Finset.sum_add_distrib,one]

private theorem transit_send {s t : Config Node Edge} {e : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.send e m) t) : totalTransit t = totalTransit s+1 := by
  apply sum_added _ _ e
  · rw [sent_appends move,List.length_append]; rfl
  · intro d other
    rw [channel_unchanged move (by simpa [trafficPort,eq_comm] using other)]

private theorem transit_receive {s t : Config Node Edge} {e : Edge} {m : ℝ≥0}
    (move : (network G root w).step s (.receive e m) t) : totalTransit s = totalTransit t+1 := by
  apply sum_added _ _ e
  · rw [received_removes move,List.length_cons]
  · intro d other
    rw [channel_unchanged move (by simpa [trafficPort,eq_comm] using other)]

private def actualEvents (r : Path (Config Node Edge) (Act Node Edge)) : Nat → Nat :=
  Word.rank (fun k => (r.events.get? k).isSome)

theorem event_balance (run : r.IsExecution (network G root w)) (live : NoStops r) (k : Nat) :
    actualEvents r k + totalTransit (r.stateAt k) = 2*PointToPoint.sendCount r k := by
  induction k with
  | zero =>
    have empty (e : Edge) : inTransit (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [actualEvents,Word.rank,totalTransit,PointToPoint.sendCount,empty]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [actualEvents,Word.rank,Path.stateAt,PointToPoint.sendCount,Word.count_succ,hit] using ih
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have move := run.2 _ _ _ hit
      have advance : actualEvents r (k+1) = actualEvents r k+1 := by simp [actualEvents,Word.rank,hit]
      rw [Path.poststate hit,advance]
      cases a with
      | stop i => exact (live k i t hit).elim
      | invoke _ x | internal _ x | respond _ x => exact x.elim
      | send e m =>
        rw [PointToPoint.sendCount_at_send hit,transit_send move]
        omega
      | receive e m =>
        have same : PointToPoint.sendCount r (k+1) = PointToPoint.sendCount r k := by
          simp [PointToPoint.sendCount,Word.count_succ,hit]
        rw [same]
        have removes := transit_receive move
        omega

variable [Fintype Node]

/-- A uniform bound on the length of every actual initialized finite
execution that does not contain a stop input. -/
theorem finite_stop_free_event_bound (G : Wiring Node Edge) (root : Node) (w : Weights G) :
    ∃ cap, ∀ s t actions, (network G root w).initial s →
      Execution (network G root w) s actions t → (∀ i, .stop i ∉ actions) → actions.length ≤ cap := by
  obtain ⟨costs,cover⟩ := finite_candidate_values G w
  refine ⟨2*(Fintype.card Edge*costs.card),?_⟩
  intro s t labels initial finite stopFree
  obtain ⟨events,values,legal,_⟩ := finite.exists_path
  let r := Path.ofList s events
  have run : r.IsExecution (network G root w) := ⟨initial,legal⟩
  have quiet : NoStops r := by
    intro k i t hit
    change events[k]? = some (.stop i,t) at hit
    exact stopFree i (values ▸ List.mem_map.mpr ⟨(.stop i,t),List.mem_iff_getElem?.mpr ⟨k,hit⟩,rfl⟩)
  have all (n : Nat) (inside : n ≤ events.length) : actualEvents r n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have present : (r.events.get? n).isSome = true := by
        change (events[n]?).isSome = true
        rw [List.getElem?_eq_getElem (by omega : n < events.length)]; rfl
      change actualEvents r n + (if (r.events.get? n).isSome then 1 else 0) = n+1
      rw [ih (by omega),present]
      rfl
  have balance := event_balance run quiet events.length
  have budget := sends_le_candidate_budget run costs (fun n i m => cover run n i m) events.length
  have len : labels.length = events.length := by rw [← values,List.length_map]
  rw [len,← all _ le_rfl]
  omega

theorem eventually_no_events (run : r.IsExecution (network G root w)) (live : NoStops r) :
    ∃ k, ∀ j ≥ k, r.events.get? j = none := by
  classical
  obtain ⟨costs,cover⟩ := finite_candidate_values G w
  let seen := actualEvents r
  let reached (n : Nat) := ∃ k, seen k = n
  let bound := 2*(Fintype.card Edge * costs.card)
  have fits (k : Nat) : seen k ≤ bound := by
    have bal := event_balance run live k
    have budget := sends_le_candidate_budget run costs (fun n i m => cover run n i m) k
    dsimp [seen,bound]
    omega
  obtain ⟨k,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
  refine ⟨k,?_⟩
  intro j after
  cases hit : r.events.get? j with
  | none => rfl
  | some event =>
    have mono : seen k ≤ seen j := Word.rank_mono _ after
    have advances : seen (j+1) = seen j+1 := by simp [seen,actualEvents,Word.rank,hit]
    have peak : seen (j+1) ≤ seen k := by
      rw [top]
      exact Nat.le_findGreatest (P := reached) (fits (j+1)) ⟨_,rfl⟩
    omega

theorem eventually_quiescent (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k, (∀ j ≥ k, r.events.get? j = none) ∧
      ∀ c, ¬ (tasks G root w).Enabled c (r.stateAt k) := by
  obtain ⟨k,done⟩ := eventually_no_events fair.1 live
  have constant (j : Nat) (later : k ≤ j) : r.stateAt j = r.stateAt k := by
    induction later with
    | refl => rfl
    | @step n le ih => simp [Path.stateAt,done n le,ih]
  refine ⟨k,done,?_⟩
  intro c enabled
  rcases fair.2 c with progress | off
  · obtain ⟨j,later,a,t,hit,_⟩ := progress k
    rw [done j later] at hit
    contradiction
  · obtain ⟨j,later,disabled⟩ := off k
    exact disabled ((constant j later).symm ▸ enabled)

end DistributedAlgorithms.AsyncBellmanFord
