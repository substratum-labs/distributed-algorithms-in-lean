import DistributedAlgorithms.IOA.AsyncHybridBFSWorkSteps

namespace DistributedAlgorithms.HybridBFS

open IOA
open scoped BigOperators
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {b : Block} {old : Node → Option Nat} {parents : Node → Option Edge}

def localBudget (G : Wiring Node Edge) (b : Block) (s : Config Node Edge) (e : Edge) : Nat :=
  let search := (node s (G.source e)).search
  (search.pending e).length + remaining b search.distance

private theorem send_budget_step {s t : Config Node Edge} {d : Edge} {m : Frame}
    (move : (network G b old parents).step s (.send d m) t) (e : Edge) :
    localBudget G b t e + (if d = e then 1 else 0) = localBudget G b s e := by
  obtain ⟨_,_,tail,head,post⟩ := owner_step move
  simp only [owner] at head post
  by_cases same : d = e
  · subst e
    simp [localBudget,post,head]
    omega
  · have off : e ≠ d := Ne.symm same
    by_cases here : G.source d = G.source e
    · unfold localBudget
      rw [← here,post]
      simp [Function.update_of_ne off,same]
    · simp [localBudget,other_node move here,same]

theorem receive_budget_step {s t : Config Node Edge} {d : Edge} {m : Frame}
    (move : (network G b old parents).step s (.receive d m) t) (e : Edge) :
    localBudget G b t e ≤ localBudget G b s e := by
  obtain ⟨_,post⟩ := receive_step move
  by_cases here : G.target d = G.source e
  · unfold localBudget
    rw [← here,post]
    by_cases stopped : (node s (G.target d)).stopped = true
    · rw [ite_eq_left stopped]
    · rw [ite_eq_right stopped]
      exact receive_preserves_port_budget _ b d e m _
  · simp [localBudget,other_node move here]

variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
def sendsOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? k with
    | some (.send d _,_) => decide (d = e)
    | _ => false

omit [DecidableEq Node] in
def trafficOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? k with
    | some (a,_) => decide (trafficPort a = some e)
    | none => false

/-- The per-port budget charges every actual send. Two units of the
local budget pay for the send and its matching physical receive. -/
theorem work_port_cost (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (k : Nat) :
    sendsOn r e k + localBudget G b (r.stateAt k) e ≤ b.width ∧
      trafficOn r e k + 2*localBudget G b (r.stateAt k) e +
        (transit (r.stateAt k) e).length ≤ 2*b.width := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) (G.source e) = initial G b old parents (G.source e) :=
      run.1 (.inl (G.source e))
    have empty : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    have bound := initial_port_budget (G := G) old parents (G.source e) e (oldWithin _)
    have prior : localBudget G b (r.stateAt 0) e ≤ b.width := by
      simpa [localBudget,start] using bound
    simp only [sendsOn,trafficOn,Word.rank,Nat.zero_add,empty,List.length_nil,Nat.add_zero]
    omega
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [sendsOn,trafficOn,Word.rank,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      cases a with
      | invoke _ x | internal _ x | respond _ x => exact x.elim
      | stop i => exact (live k i t hit).elim
      | send d m =>
        have charge := send_budget_step move e
        by_cases same : d = e
        · subst d
          have sent : sendsOn r e (k+1) = sendsOn r e k+1 := by
            simp [sendsOn,Word.rank,hit]
          have traffic : trafficOn r e (k+1) = trafficOn r e k+1 := by
            simp [trafficOn,Word.rank,hit,trafficPort]
          rw [sent,traffic,sent_appends move,List.length_append]
          simp only [ite_true,List.length_singleton] at charge ⊢
          omega
        · have sent : sendsOn r e (k+1) = sendsOn r e k := by
            simp [sendsOn,Word.rank,hit,same]
          have traffic : trafficOn r e (k+1) = trafficOn r e k := by
            simp [trafficOn,Word.rank,hit,trafficPort,same]
          rw [sent,traffic,channel_unchanged move (by simp [trafficPort,same])]
          simp only [ite_eq_right same,Nat.add_zero] at charge
          rw [charge]
          exact ih
      | receive d m =>
        have charge := receive_budget_step move e
        have sent : sendsOn r e (k+1) = sendsOn r e k := by
          simp [sendsOn,Word.rank,hit]
        by_cases same : d = e
        · subst d
          have traffic : trafficOn r e (k+1) = trafficOn r e k+1 := by
            simp [trafficOn,Word.rank,hit,trafficPort]
          have queue := congrArg List.length (received_removes move)
          simp only [List.length_cons] at queue
          rw [sent,traffic]
          omega
        · have traffic : trafficOn r e (k+1) = trafficOn r e k := by
            simp [trafficOn,Word.rank,hit,trafficPort,same]
          rw [sent,traffic,channel_unchanged move (by simp [trafficPort,same])]
          omega

variable [Fintype Edge]

omit [DecidableEq Node] in
theorem work_total_sends_eq_ports (k : Nat) :
    PointToPoint.sendCount r k = ∑ e : Edge, sendsOn r e k := by
  induction k with
  | zero => simp [PointToPoint.sendCount,Word.count,sendsOn,Word.rank]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      simpa [PointToPoint.sendCount,Word.count_succ,sendsOn,Word.rank,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | send d m =>
        have one : (∑ e : Edge, if d = e then (1 : Nat) else 0) = 1 := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ off
            simp [Ne.symm off]
          · simp
        calc
          PointToPoint.sendCount r (k+1) =
              (∑ e : Edge, sendsOn r e k) + (∑ e : Edge, if d = e then 1 else 0) := by
            rw [PointToPoint.sendCount_at_send hit,ih,one]
          _ = ∑ e : Edge, sendsOn r e (k+1) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e _
            simp [sendsOn,Word.rank,hit]
      | receive | stop | invoke | internal | respond =>
        simpa [PointToPoint.sendCount,Word.count_succ,sendsOn,Word.rank,hit] using ih

/-- At most width times the number of directed ports actual exploration
sends occur in any finite prefix of a stop-free block. -/
theorem work_message_bound (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge*b.width := by
  rw [work_total_sends_eq_ports]
  calc
    (∑ e : Edge, sendsOn r e k) ≤ ∑ _e : Edge, b.width := by
      apply Finset.sum_le_sum
      intro e _
      exact (Nat.le_add_right _ _).trans (work_port_cost run live oldWithin e k).1
    _ = Fintype.card Edge*b.width := by simp

/-- Finitely many actual sends and receives are possible even before
weak fairness is used to show that the endpoint and channel queues drain. -/
theorem work_eventually_stops_moving (run : r.IsExecution (network G b old parents)) (live : NoStops r)
    (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, r.events.get? k = none := by
  classical
  have stable (e : Edge) : ∃ cut, ∀ k ≥ cut, (r.events.get? k).map (fun event => trafficPort event.1) ≠
      some (some e) := by
    let seen := trafficOn r e
    let reached (n : Nat) := ∃ k, seen k = n
    have fits (k : Nat) : seen k ≤ 2*b.width := by
      have cap := (work_port_cost run live oldWithin e k).2
      dsimp [seen]
      omega
    obtain ⟨cut,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
    refine ⟨cut,?_⟩
    intro k later active
    cases hit : r.events.get? k with
    | none => simp [hit] at active
    | some event =>
      have onPort : trafficPort event.1 = some e := by simpa [hit] using active
      have advances : seen (k+1) = seen k+1 := by simp [seen,trafficOn,Word.rank,hit,onPort]
      have mono : seen cut ≤ seen k := Word.rank_mono _ later
      have peak : seen (k+1) ≤ seen cut := by
        rw [top]
        exact Nat.le_findGreatest (P := reached) (fits (k+1)) ⟨_,rfl⟩
      omega
  choose cut exhausted using stable
  refine ⟨Finset.univ.sup cut,?_⟩
  intro k later
  cases hit : r.events.get? k with
  | none => rfl
  | some event =>
    obtain ⟨a,t⟩ := event
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop i => exact (live k i t hit).elim
    | send e m | receive e m =>
      have byCut : cut e ≤ k := (Finset.le_sup (f := cut) (Finset.mem_univ e)).trans later
      exact (exhausted e k byCut (by simp [hit,trafficPort])).elim

end DistributedAlgorithms.HybridBFS
