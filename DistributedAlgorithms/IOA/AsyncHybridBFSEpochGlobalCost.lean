import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalCost

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
private theorem unique_send_port (d : Edge) : (∑ e : Edge, if d = e then (1 : Nat) else 0) = 1 := by
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ different
    simp [Ne.symm different]
  · simp

omit [DecidableEq Node] in
/-- Summing directed-port counts is exactly the standard global count
of physical sends. No tags or payloads are identified by this count. -/
theorem window_sends_from_zero (r : Path (Config Node Edge) (Act Node Edge)) (n : Nat) :
    windowSends r 0 n = PointToPoint.sendCount r n := by
  induction n with
  | zero => simp [windowSends,phaseSentOn,PointToPoint.sendCount,Word.count,Word.rank]
  | succ n ih =>
    simp only [windowSends,phaseSentOn,PointToPoint.sendCount,Word.count,Word.rank,Nat.zero_add,
      Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    rcases Option.eq_none_or_eq_some (r.events.get? n) with hit | ⟨⟨a,t⟩,hit⟩
    · simp [hit]
    · cases a with
      | invoke _ x => exact x.elim
      | internal | respond | stop | receive => simp [hit]
      | send d p => simp [hit,unique_send_port d]

variable [Fintype Node] [Countable Node] [Countable Edge]

theorem budget_until_finish {first epoch : Nat}
    {old : Node → Option Nat} {parents : Node → Option Edge}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r) (positive : 0 < width)
    (allowance : Nat → (Node → Option Nat) → Nat)
    (decreases : ∀ h before next,
      (∀ i, (before i).isSome = true → (next i).isSome = true) →
      (∃ i, before i = none ∧ (next i).isSome = true) →
      (∃ i d, (blockAt width h).base < d ∧ i ∈ frontier G root d) →
      allowance (h+1) next < allowance h before)
    (seed : PhaseSeed G root width r first epoch old parents) :
    ∃ n ≥ first, finishedAt r G root n ∧
      windowSends r first (n+1-first) ≤ (allowance epoch old + 1) *
        roundSendBudget (Fintype.card Edge) width ∧
      n+1-first ≤ (allowance epoch old + 1) *
        roundEventBudget (Fintype.card Node) (Fintype.card Edge) width := by
  let budget := roundSendBudget (Fintype.card Edge) width
  let eventBudget := roundEventBudget (Fintype.card Node) (Fintype.card Edge) width
  have byMeasure (measure : Nat) :
      ∀ first epoch old parents, allowance epoch old = measure →
        PhaseSeed G root width r first epoch old parents →
        ∃ n ≥ first, finishedAt r G root n ∧ windowSends r first (n+1-first) ≤ (measure+1)*budget ∧
          n+1-first ≤ (measure+1)*eventBudget := by
    induction measure using Nat.strong_induction_on with
    | ind measure smaller =>
      intro first epoch old parents equal seed
      rcases fair_phase_outcome_cost fair noStops positive seed with ⟨n,after,finish,sent,events⟩ |
        ⟨next,later,depths,choices,newSeed,kept,growth,distance,used,advanced⟩
      · have one : 1 ≤ measure+1 := by omega
        exact ⟨n,after,finish,sent.trans (by simpa using Nat.mul_le_mul_right budget one),
          events.trans (by simpa using Nat.mul_le_mul_right eventBudget one)⟩
      · have less := decreases epoch old depths kept growth distance
        rw [equal] at less
        obtain ⟨n,after,finish,remaining,remainingEvents⟩ := smaller _ less next (epoch+1) depths choices rfl newSeed
        have cumulative : n+1-first = (next-first)+(n+1-next) := by omega
        have afterFirst : first ≤ next := later.le
        have sum : windowSends r first (n+1-first) =
            windowSends r first (next-first) + windowSends r next (n+1-next) := by
          rw [cumulative, windowSends_split, Nat.add_sub_of_le afterFirst]
        have smallerBudget : (allowance (epoch+1) depths+1)*budget ≤ measure*budget :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt less)
        have smallerEvents : (allowance (epoch+1) depths+1)*eventBudget ≤ measure*eventBudget :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt less)
        refine ⟨n,afterFirst.trans after,finish,?_,?_⟩
        · rw [sum, Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add used (remaining.trans smallerBudget)).trans (by rw [Nat.add_comm])
        · rw [cumulative, Nat.add_mul, Nat.one_mul]
          exact (Nat.add_le_add advanced (remainingEvents.trans smallerEvents)).trans (by rw [Nat.add_comm])
  exact byMeasure _ first epoch old parents rfl seed

private theorem whole_run_sends_bound {allowance : Nat → (Node → Option Nat) → Nat}
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r) (positive : 0 < width)
    (decreases : ∀ h before next,
      (∀ i, (before i).isSome = true → (next i).isSome = true) →
      (∃ i, before i = none ∧ (next i).isSome = true) →
      (∃ i d, (blockAt width h).base < d ∧ i ∈ frontier G root d) →
      allowance (h+1) next < allowance h before) (length : Nat) :
    PointToPoint.sendCount r length ≤ (allowance 0 (initialDepths root)+1) *
      roundSendBudget (Fintype.card Edge) width + Fintype.card Edge := by
  obtain ⟨n,_,finished,main,_⟩ := budget_until_finish fair noStops positive allowance decreases
    (initial_phase_seed fair.1)
  rw [Nat.sub_zero] at main
  rw [← window_sends_from_zero]
  by_cases before : length ≤ n+1
  · exact ((windowSends_mono r 0 before).trans main).trans (Nat.le_add_right _ _)
  · obtain ⟨⟨t,finish⟩,_,cut,_,_⟩ := finished
    have later : n+1 ≤ length := by omega
    have final : windowSends r (n+1) (length-(n+1)) ≤ Fintype.card Edge :=
      terminal_total_sends_bound fair.1 noStops finish cut _
    have partition : windowSends r 0 length =
        windowSends r 0 (n+1) + windowSends r (n+1) (length-(n+1)) := by
      have sum := windowSends_split r 0 (n+1) (length-(n+1))
      rw [Nat.add_sub_of_le later,Nat.zero_add] at sum
      exact sum
    rw [partition]
    exact Nat.add_le_add main final

omit [Countable Node] in
private theorem initial_unknown_count_succ (root : Node) :
    unknownCount (initialDepths root)+1 = Fintype.card Node := by
  have onlyRoot : Finset.univ.filter (fun i : Node => (initialDepths root i).isSome) = {root} := by
    ext i
    by_cases here : i = root <;> simp [initialDepths,here]
  have positive : 0 < Fintype.card Node := Fintype.card_pos_iff.mpr ⟨root⟩
  unfold unknownCount
  rw [onlyRoot,Finset.card_singleton]
  omega

/-- Every finite prefix of the actual weakly fair run sends at most one
block budget per vertex, plus one terminal send on each directed port. -/
theorem fair_hybrid_total_sends_bound (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) (length : Nat) :
    PointToPoint.sendCount r length ≤ Fintype.card Node *
      roundSendBudget (Fintype.card Edge) width + Fintype.card Edge := by
  have sends := whole_run_sends_bound fair noStops positive
    (allowance := fun _ depth => unknownCount depth)
    (fun _ _ _ kept growth _ => more_labels_fewer_unknown kept growth) length
  simpa only [initial_unknown_count_succ] using sends

/-- If H bounds the shortest-hop depths of all root-reachable vertices,
at most ceil(H / width) growth rounds and one final round are charged. -/
theorem fair_hybrid_total_sends_hop_bound (fair : r.IsFairExecution (tasks G root width))
    (noStops : NoStops r) (positive : 0 < width) (H : Nat)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) (length : Nat) :
    PointToPoint.sendCount r length ≤ (((H+width-1)/width)+1) *
      roundSendBudget (Fintype.card Edge) width + Fintype.card Edge := by
  let cap := (H+width-1)/width
  have decreases (h : Nat) (before next : Node → Option Nat)
      (kept : ∀ i, (before i).isSome = true → (next i).isSome = true)
      (growth : ∃ i, before i = none ∧ (next i).isSome = true)
      (layer : ∃ i d, (blockAt width h).base < d ∧ i ∈ frontier G root d) :
      cap-(h+1) < cap-h := by
    obtain ⟨i,d,beyond,found⟩ := layer
    have within := reachableWithin i d found
    change h*width < d at beyond
    have nextFits : h+1 ≤ cap := by
      apply (Nat.le_div_iff_mul_le positive).mpr
      rw [Nat.add_mul,Nat.one_mul]
      omega
    omega
  have sends := whole_run_sends_bound fair noStops positive
    (allowance := fun h _ => cap-h) decreases length
  simpa only [Nat.sub_zero] using sends


end DistributedAlgorithms.HybridBFS.Epochs

