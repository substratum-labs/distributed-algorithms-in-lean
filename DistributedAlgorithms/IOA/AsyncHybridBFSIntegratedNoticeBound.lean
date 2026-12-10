import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedNoticeTraffic
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedTraffic
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedSearchCost

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def isSearchFrame : Frame → Bool
  | .work (.search _) => true
  | _ => false

def isRegistrationFrame : Frame → Bool
  | .work (.register _) => true
  | _ => false

omit [DecidableEq Node] in
private theorem sum_port_charge (port : Edge) (charge : Bool) :
    (∑ e : Edge, if (decide (port = e) && charge) = true then 1 else (0 : Nat)) =
      if charge then 1 else 0 := by
  cases charge
  · simp
  · simp only [Bool.and_true, decide_eq_true_eq, ite_true]
    rw [Finset.sum_eq_single port]
    · simp
    · intro e _ different
      simp [Ne.symm different]
    · simp

omit [DecidableEq Node] in
theorem sum_search_sends (n : Nat) :
    (∑ e : Edge, sentOn e isSearchFrame r n) = searchSendCount r n := by
  induction n with
  | zero => simp [sentOn, searchSendCount, Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn, searchSendCount, Word.rank, hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ impossible => exact impossible.elim
      | internal | stop | respond =>
        simpa [sentOn, searchSendCount, Word.rank, isSearchSend, searchAction, isWorkSend, hit] using ih
      | receive port frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn, searchSendCount, Word.rank, isSearchSend, searchAction, isWorkSend, hit] using ih
        | work job =>
          cases job <;> simpa [sentOn, searchSendCount, Word.rank, isSearchSend, searchAction, isWorkSend, hit] using ih
      | send port frame =>
        simp only [sentOn, searchSendCount, Word.rank, hit, Option.elim_some,
          Finset.sum_add_distrib] at ih ⊢
        rw [ih, sum_port_charge]
        cases frame with
        | acknowledgment => rfl
        | work job => cases job <;> rfl

omit [DecidableEq Node] in
theorem sum_search_receives (n : Nat) :
    (∑ e : Edge, recvOn e isSearchFrame r n) = searchReceiveCount r n := by
  induction n with
  | zero => simp [recvOn, searchReceiveCount, Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [recvOn, searchReceiveCount, Word.rank, hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ impossible => exact impossible.elim
      | internal | stop | respond | send =>
        simpa [recvOn, searchReceiveCount, Word.rank, countsSearchReceive, hit] using ih
      | receive port frame =>
        simp only [recvOn, searchReceiveCount, Word.rank, hit, Option.elim_some,
          Finset.sum_add_distrib] at ih ⊢
        rw [ih, sum_port_charge]
        cases frame with
        | acknowledgment => rfl
        | work job => cases job <;> rfl

omit [DecidableEq Node] in
theorem sum_registration_sends (n : Nat) :
    (∑ e : Edge, sentOn e isRegistrationFrame r n) = registrationSendCount r n := by
  induction n with
  | zero => simp [sentOn, registrationSendCount, Word.rank]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn, registrationSendCount, Word.rank, hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ impossible => exact impossible.elim
      | internal | stop | respond | receive =>
        simpa [sentOn, registrationSendCount, Word.rank, countsRegistrationSend, hit] using ih
      | send port frame =>
        simp only [sentOn, registrationSendCount, Word.rank, hit, Option.elim_some,
          Finset.sum_add_distrib] at ih ⊢
        rw [ih, sum_port_charge]
        cases frame with
        | acknowledgment => rfl
        | work job => cases job <;> rfl

theorem actual_search_receives_le_sends (run : r.IsExecution (network G root b old parents)) (n : Nat) :
    searchReceiveCount r n ≤ searchSendCount r n := by
  rw [← sum_search_receives, ← sum_search_sends]
  apply Finset.sum_le_sum
  intro e _
  have balance := channel_traffic_balance run e isSearchFrame n
  omega

variable [Fintype Node]

theorem actual_registration_send_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (n : Nat) :
    registrationSendCount r n ≤ 2 * (Fintype.card Edge * b.width) := by
  have charged := actual_notice_balance run n
  have received := actual_search_receives_le_sends run n
  have sent := controller_search_message_bound run live oldWithin n
  omega


end DistributedAlgorithms.HybridBFS.Integrated

