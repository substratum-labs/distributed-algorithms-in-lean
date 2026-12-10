import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedNoticeBound
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedWakeCost

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open scoped BigOperators
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] [Fintype Edge] in
theorem work_sends_by_kind (e : Edge) (n : Nat) :
    sentOn e isWork r n = sentOn e isSearchFrame r n + wakeSendsOn r e n + sentOn e isRegistrationFrame r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ x => exact x.elim
      | internal | respond | stop =>
        simpa [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit,countsWake] using ih
      | receive d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit,countsWake] using ih
        | work job =>
          cases job <;> simpa [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit,countsWake] using ih
      | send d frame =>
        cases frame with
        | acknowledgment =>
          simpa [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit,isWork,isRegistrationFrame,countsWake] using ih
        | work job =>
          cases job <;> by_cases atPort : d = e <;>
            simp [sentOn,isSearchFrame,wakeSendsOn,Word.rank,hit,isWork,isRegistrationFrame,countsWake,
              atPort] at ih ⊢ <;> omega

variable [Fintype Node]

theorem port_work_limit (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (n : Nat) :
    sentOn e isWork r n ≤ 3*(Fintype.card Edge*b.width) + 1 := by
  have search := controller_search_message_bound run live oldWithin n
  have wake := actual_wake_cost run e n
  rw [work_sends_by_kind]
  have searchOn : sentOn e isSearchFrame r n ≤ searchSendCount r n := by
    rw [← sum_search_sends]
    exact Finset.single_le_sum (f := fun d => sentOn d isSearchFrame r n)
      (fun d _ => Nat.zero_le _) (Finset.mem_univ e)
  have registration := actual_registration_send_bound run live oldWithin n
  have onePort : sentOn e isRegistrationFrame r n ≤ registrationSendCount r n := by
    rw [← sum_registration_sends]
    exact Finset.single_le_sum (f := fun d => sentOn d isRegistrationFrame r n)
      (fun d _ => Nat.zero_le _) (Finset.mem_univ e)
  omega

omit [DecidableEq Node] [Fintype Edge] [Fintype Node] in
def communicationOn (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) : Nat → Nat :=
  Word.rank fun k =>
    (r.events.get? k).elim false (fun event => decide (channelPort event.1 = some e))

omit [DecidableEq Node] [Fintype Edge] [Fintype Node] in
theorem communication_on_partition (e : Edge) (n : Nat) :
    communicationOn r e n = sentOn e isWork r n + recvOn e isWork r n +
      sentOn e isAck r n + recvOn e isAck r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [communicationOn,sentOn,recvOn,Word.rank,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      cases a with
      | invoke _ x => exact x.elim
      | internal | respond | stop =>
        simpa [communicationOn,sentOn,recvOn,Word.rank,channelPort,hit] using ih
      | send d frame | receive d frame =>
        cases frame <;> by_cases here : d = e <;>
          simp [communicationOn,sentOn,recvOn,Word.rank,channelPort,hit,isWork,isAck,here] at ih ⊢ <;> omega

theorem communication_on_bound (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) (e : Edge) (n : Nat) :
    communicationOn r e n ≤ 4*(3*(Fintype.card Edge*b.width)+1) := by
  have forward := port_work_limit run live oldWithin e n
  have reverse := port_work_limit run live oldWithin (G.reverse e) n
  obtain ⟨_,workReceive,_⟩ := actual_ack_cost run live e n
  obtain ⟨ackSend,workReceiveReverse,ackReceive⟩ := actual_ack_cost run live (G.reverse e) n
  rw [G.reverse_reverse] at ackSend ackReceive
  rw [communication_on_partition]
  omega

/-- All actual link traffic stops after a finite boundary. This bound
combines search projection, the budget for generated notices and acknowledgment conservation. -/
theorem actual_communication_exhausts (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, ∀ a t, r.events.get? k = some (a,t) → channelPort a = none := by
  classical
  have stable (e : Edge) : ∃ cut, ∀ k ≥ cut,
      (r.events.get? k).map (fun event => channelPort event.1) ≠ some (some e) := by
    let seen := communicationOn r e
    let reached (n : Nat) := ∃ k, seen k = n
    have fits (k : Nat) : seen k ≤ 4*(3*(Fintype.card Edge*b.width)+1) :=
      communication_on_bound run live oldWithin e k
    obtain ⟨cut,top⟩ := Nat.findGreatest_spec (P := reached) (fits 0) ⟨0,rfl⟩
    refine ⟨cut,?_⟩
    intro k later active
    cases hit : r.events.get? k with
    | none => simp [hit] at active
    | some event =>
      have onPort : channelPort event.1 = some e := by simpa [hit] using active
      have inc : seen (k+1) = seen k+1 := by simp [seen,communicationOn,Word.rank,hit,onPort]
      have mono : seen cut ≤ seen k := Word.rank_mono _ later
      have peak : seen (k+1) ≤ seen cut := by
        rw [top]
        exact Nat.le_findGreatest (P := reached) (fits (k+1)) ⟨_,rfl⟩
      omega
  choose cut finished using stable
  refine ⟨Finset.univ.sup cut,?_⟩
  intro k after a t hit
  cases active : channelPort a with
  | none => rfl
  | some e =>
    have past : cut e ≤ k := (Finset.le_sup (f := cut) (Finset.mem_univ e)).trans after
    exact (finished e k past (by simp [hit,active])).elim


end DistributedAlgorithms.HybridBFS.Integrated

