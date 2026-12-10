import DistributedAlgorithms.IOA.AsyncLayeredBFSOutputClock
import DistributedAlgorithms.IOA.AsyncLayeredBFSMessageBound

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

private def portSends (e : Edge) (r : Path (Config Node Edge) (Act Node Edge)) (k : Nat) : Nat :=
  occurrences r (sentOn e (fun _ => true)) k

omit [DecidableEq Node] [Countable Node] [Countable Edge] in
private theorem port_partition (e : Edge) (k : Nat) :
    portSends e r k =
      occurrences r (sentOn e isSearch) k + occurrences r (sentOn e isAnswer) k +
      occurrences r (sentOn e fun m => (phaseNumber m).isSome) k +
      occurrences r (sentOn e fun m => (returnNumber m).isSome) k +
      occurrences r (sentOn e isFinish) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [portSends,occurrences,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have one : sentOn e (fun _ => true) act =
          sentOn e isSearch act + sentOn e isAnswer act +
          sentOn e (fun m => (phaseNumber m).isSome) act +
          sentOn e (fun m => (returnNumber m).isSome) act + sentOn e isFinish act := by
        cases act <;> try rfl
        case send port frame =>
          by_cases here : port = e
          · cases frame <;> simp [sentOn,here,isSearch,isAnswer,phaseNumber,returnNumber,isFinish]
          · simp [sentOn,here]
      have shuffle (a b c d e v w x y z : Nat) :
          (a+b+c+d+e)+(v+w+x+y+z) = (a+v)+(b+w)+(c+x)+(d+y)+(e+z) := by omega
      change occurrences r (sentOn e fun _ => true) (k+1) = _
      simp only [occurrences,hit,one]
      rw [show occurrences r (sentOn e fun _ => true) k = _ from ih]
      exact shuffle _ _ _ _ _ _ _ _ _ _

private theorem port_sends_le_terminal_budget (fair : r.IsFairExecution (tasks G root))
    {b H : Nat} (finish : RootFinishesAt r root b H) (e : Edge) (k : Nat) :
    portSends e r k ≤ 2*(H+1)+3 := by
  rw [port_partition]
  have search := search_send_count_le_one fair.1 e k
  have answer := answer_send_count_le_one fair.1 e k
  have phases := phase_count_bound fair finish e k
  have returns := return_count_bound fair.1 finish e k
  have final := finish_send_count_le_one fair.1 e k
  omega

omit [DecidableEq Node] [Countable Node] [Countable Edge] in
private theorem port_sends_mono (e : Edge) :
    Monotone (portSends e r) := by
  intro a b later
  induction later with
  | refl => rfl
  | @step k _ ih =>
    apply ih.trans
    unfold portSends
    exact Nat.le_add_right _ _

/-- Each member of a currently queued prefix consumes a distinct future
send on its port, despite concurrent appends and unrelated events. -/
theorem pending_prefix_forces_send_increase
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell : Duration}
    (e : Edge) (cap : bound (sendTask (G := G) (root := root) e) = some ell)
    (frames : List Frame) {a : Nat} {rest : List Frame}
    (queued : (node (r.stateAt a) (G.source e)).pending e = frames++rest) :
    ∃ k ≥ a, portSends e r a + frames.length ≤ portSends e r k := by
  induction frames generalizing a rest with
  | nil => exact ⟨a,le_rfl,by simp⟩
  | cons m tail ih =>
    obtain ⟨j,after,u,extra,hit,_,remains⟩ := first_send_by run live clock e cap queued
    have carried : (node (r.stateAt (j+1)) (G.source e)).pending e = tail++(rest++extra) := by
      rw [Path.poststate hit,remains]
      exact List.append_assoc tail rest extra
    obtain ⟨k,later,count⟩ := ih carried
    have mono : portSends e r a ≤ portSends e r j := port_sends_mono e after
    have one : portSends e r (j+1) = portSends e r j + 1 := by simp [portSends,occurrences,hit,sentOn]
    rw [one] at count
    exact ⟨k,after.trans ((Nat.le_succ j).trans later),by simp only [List.length_cons]; omega⟩

/-- The actual local outgoing queues require at most one entry for each
search, answer, and finish class, and one announcement and return per
possible phase tag. The bound follows from distinct future sends. -/
theorem local_queue_length_le_port_budget
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {ell : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some ell)
    {b H : Nat} (finish : RootFinishesAt r root b H) (a : Nat) (e : Edge) :
    ((node (r.stateAt a) (G.source e)).pending e).length ≤ 2*(H+1)+3 := by
  obtain ⟨k,_,count⟩ := pending_prefix_forces_send_increase fair.1 live clock e (sendCap e)
    ((node (r.stateAt a) (G.source e)).pending e) (a := a) (rest := []) (by simp)
  have budget := port_sends_le_terminal_budget fair finish e k
  omega

variable [Fintype Edge] [Finite Node]

/-- Derive the complete root deadline from admissible local send and
command bounds and a congestion-free wire cap. The local queue budget is
proved for this execution rather than supplied by the caller. -/
theorem layered_bfs_root_finish_time_of_wire
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {d : ℝ≥0} {ell wireSend : Duration} (wire : WireDeliveryCap r time d)
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some wireSend)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) ((↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d) ell.val := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  have queueLimit := local_queue_length_le_port_budget fair live clock sendCap finish
  have delivery := pending_cap_from_wire fair.1 live clock _ sendCap wire queueLimit
  refine ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,?_⟩
  obtain ⟨active,t,hit,_⟩ := finish
  exact root_completion_within_cumulative_budget fair.1 live clock delivery beginCap completeCap ⟨active,t,hit⟩

/-- The wire-cap model gives the same terminal phase and a deadline for
every reachable parent report, using the proved local queue bound. -/
theorem layered_bfs_reports_within_time_of_wire
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {d : ℝ≥0} {ell wireSend : Duration} (wire : WireDeliveryCap r time d)
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some wireSend)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    (outputCap : ∀ i, bound (clockOutputTask G root i) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      let delta := (↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val ∧
      ∀ i depth, i ∈ frontier G root depth →
        ∃ j p t, r.events.get? j = some (.respond i p,t) ∧
          time (j+1) ≤ phaseSeriesBudget (H+1) delta ell.val+(depth : ℝ≥0)*delta+ell.val := by
  obtain ⟨b,H,finish,eccentricity,rootDue⟩ :=
    layered_bfs_root_finish_time_of_wire fair live clock wire sendCap beginCap completeCap
  let delta := (↑(2*(H+1)+3) : ℝ≥0)*wireSend.val+d
  refine ⟨b,H,finish,eccentricity,rootDue,?_⟩
  intro i depth shortest
  have queueLimit := local_queue_length_le_port_budget fair live clock sendCap finish
  have delivery : PendingDeliveryCap G r time delta :=
    pending_cap_from_wire fair.1 live clock _ sendCap wire queueLimit
  obtain ⟨a,_,entry,notificationDue⟩ :=
    terminal_notification_by_depth fair.1 live clock delivery finish shortest
  have notified : (node (r.stateAt (a+1)) i).notified = true := by rw [entry]; rfl
  obtain ⟨j,p,t,hit,reportDue⟩ := notified_reports_by fair.1 live clock (outputCap i) notified
  exact ⟨j,p,t,hit,reportDue.trans (add_le_add (notificationDue.trans (add_le_add rootDue le_rfl)) le_rfl)⟩

end DistributedAlgorithms.LayeredBFS
