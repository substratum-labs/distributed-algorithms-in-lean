import DistributedAlgorithms.IOA.AsyncGHSPhysicalTestReplyBudget
import DistributedAlgorithms.IOA.AsyncGHSPhysicalReportBudget
import DistributedAlgorithms.IOA.AsyncGHSConnectBudget

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- All physical transmissions in a prefix whose packet is one of
Connect, Initiate, Test, Accept, Reject, or Report. -/
def SearchPacketSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ p m t, r.events.get? a.val = some (.send p m,t) ∧ m ≠ .changeRoot}

private abbrev SearchPacketClasses (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  ConnectSends r n ⊕ InitiateSends r n ⊕ TestSends r n ⊕ TestReplySends r n ⊕ ReportSends r n

private def searchPacketIndex {r : Path (Config Node Port) (Action Node Port)} {n : Nat} :
    SearchPacketClasses r n → Fin n
  | .inl a => a.val
  | .inr (.inl a) => a.val
  | .inr (.inr (.inl a)) => a.val
  | .inr (.inr (.inr (.inl a))) => a.val
  | .inr (.inr (.inr (.inr a))) => a.val

omit [DecidableEq Node] [DecidableEq Port] in
private theorem search_packet_classes_count
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :
    Nat.card (SearchPacketSends r n) ≤
      Nat.card (ConnectSends r n) + Nat.card (InitiateSends r n) +
      Nat.card (TestSends r n) + Nat.card (TestReplySends r n) + Nat.card (ReportSends r n) := by
  classical
  have classified (a : SearchPacketSends r n) :
      ∃ c : SearchPacketClasses r n, searchPacketIndex c = a.val := by
    obtain ⟨p,m,t,event,kind⟩ := a.property
    cases m with
    | connect l => exact ⟨.inl ⟨a.val,p,l,t,event⟩,rfl⟩
    | initiate l f mode => exact ⟨.inr (.inl ⟨a.val,p,l,f,mode,t,event⟩),rfl⟩
    | test l f => exact ⟨.inr (.inr (.inl ⟨a.val,p,l,f,t,event⟩)),rfl⟩
    | accept => exact ⟨.inr (.inr (.inr (.inl ⟨a.val,p,.accept,t,event⟩))),rfl⟩
    | reject => exact ⟨.inr (.inr (.inr (.inl ⟨a.val,p,.reject,t,event⟩))),rfl⟩
    | report v => exact ⟨.inr (.inr (.inr (.inr ⟨a.val,p,v,t,event⟩))),rfl⟩
    | changeRoot => exact (kind rfl).elim
  let map (a : SearchPacketSends r n) := (classified a).choose
  have injective : Function.Injective map := by
    intro a b equal
    exact Subtype.ext ((classified a).choose_spec.symm.trans
      ((congrArg searchPacketIndex equal).trans (classified b).choose_spec))
  have : Fintype (ConnectSends r n) := by unfold ConnectSends; infer_instance
  have := Fintype.ofFinite (InitiateSends r n)
  have : Fintype (TestSends r n) := by unfold TestSends; infer_instance
  have : Fintype (TestReplySends r n) := by unfold TestReplySends; infer_instance
  have : Fintype (ReportSends r n) := by unfold ReportSends; infer_instance
  have bounded := Nat.card_le_card_of_injective map injective
  simp only [SearchPacketClasses,Nat.card_sum] at bounded
  omega

/-- The actual six packet classes in a forest prefix have a combined
quadratic bound, with separate room for Connects and retiring Test
slots. Exact probe accounting and positive pre-debits are premises. -/
theorem physical_search_packets_le_forest_budget [Fintype Port] [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ i k, k < n → ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue) :
    Nat.card (SearchPacketSends r n) ≤
      4 * (Fintype.card Node * (BranchGraph W (r.stateAt n)).edgeSet.ncard) +
      2 * (BranchGraph W (r.stateAt n)).edgeSet.ncard + 2 * Fintype.card Port := by
  have group := search_packet_classes_count r n
  have connections := connect_sends_le_twice_branch_edges W run onePort n
  have initiating := physical_initiates_le_vertices_mul_branch_edges W run onePort n forest
  have tests := physical_tests_le_initiates_add_ports run n counts
  have replies := physical_test_replies_le_physical_tests run n counts
  have reports := physical_reports_le_physical_initiates run n counts positive
  rw [Nat.card_eq_fintype_card (α := Port)] at tests
  omega


end DistributedAlgorithms.GHS.Protocol

