import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedExhaustion

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open scoped BigOperators
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

variable [Fintype Node]

/-- Actual work sends across all ports admit a linear-in-port-count bound
for a single block, including parent withdrawals and registrations. -/
theorem total_work_sends_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (n : Nat) :
    (∑ e : Edge, sentOn e isWork r n) ≤ 3 * (Fintype.card Edge * b.width) + Fintype.card Edge := by
  simp only [work_sends_by_kind, Finset.sum_add_distrib, sum_search_sends, sum_registration_sends]
  have wake : (∑ e : Edge, wakeSendsOn r e n) ≤ Fintype.card Edge := by
    calc
      _ ≤ ∑ _ : Edge, (1 : Nat) := Finset.sum_le_sum (fun e _ => by
        have := actual_wake_cost run e n
        omega)
      _ = _ := by simp
  have search := controller_search_message_bound run live oldWithin n
  have registration := actual_registration_send_bound run live oldWithin n
  omega

/-- Including acknowledgments, the bound counts actual physical sends in
every finite prefix. Receives are accounted for separately. -/
theorem total_physical_sends_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (n : Nat) :
    (∑ e : Edge, sentOn e (fun _ => true) r n) ≤
      2 * (3 * (Fintype.card Edge * b.width) + Fintype.card Edge) := by
  have partition (e : Edge) : sentOn e (fun _ => true) r n =
      sentOn e isWork r n + sentOn e isAck r n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases hit : r.events.get? n with
      | none => simpa [sentOn,Word.rank,hit] using ih
      | some event =>
        obtain ⟨a,t⟩ := event
        cases a with
        | invoke _ impossible => exact impossible.elim
        | internal | stop | respond | receive => simpa [sentOn,Word.rank,hit] using ih
        | send d frame =>
          cases frame <;> by_cases same : d = e <;>
            simp [sentOn,Word.rank,hit,isWork,isAck,same] at ih ⊢ <;> omega
  let reversal : Edge ≃ Edge := ⟨G.reverse,G.reverse,G.reverse_reverse,G.reverse_reverse⟩
  have acknowledgment : (∑ e : Edge, sentOn e isAck r n) ≤ (∑ e : Edge, sentOn e isWork r n) := by
    rw [← reversal.sum_comp (fun e => sentOn e isAck r n)]
    apply Finset.sum_le_sum
    intro e _
    exact ((actual_ack_cost run live e n).1).trans (actual_ack_cost run live e n).2.1
  have work := total_work_sends_bound run live oldWithin n
  simp only [partition,Finset.sum_add_distrib]
  omega


end DistributedAlgorithms.HybridBFS.Integrated

