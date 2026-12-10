import DistributedAlgorithms.IOA.AsyncGHSLogMessageBound
import DistributedAlgorithms.IOA.AsyncGHSRoutePrefixBudget

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Exact §15.5.6 logarithmic `ChangeRoot` bound: when every node sends at
most one `ChangeRoot` per distinct installed level (`0 .. Nat.log 2 N`),
the total number of `ChangeRoot` sends in a prefix of length `n` is at
most `Fintype.card Node * (Nat.log 2 (Fintype.card Node) + 1)`. -/
theorem changeRoot_sends_le_card_mul_log2_succ [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (upper : ∀ m ≤ n, ∀ x, (r.stateAt m (.inl x)).level ≤ completedLevels W r m x)
    (onePerLevel : ∀ a b, a < b → b < n → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot,t) →
      r.events.get? b = some (.send q .changeRoot,u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level) :
    Nat.card (ChangeRootSends r n) ≤
      Fintype.card Node * (Nat.log 2 (Fintype.card Node) + 1) := by
  classical
  let L := Nat.log 2 (Fintype.card Node)
  let portOf (a : ChangeRootSends r n) : Port := a.property.choose
  have portSpec (a : ChangeRootSends r n) :
      ∃ t, r.events.get? a.val.val = some (.send (portOf a) .changeRoot,t) :=
    a.property.choose_spec
  let map (a : ChangeRootSends r n) : Node × Fin (L + 1) :=
    (W.source (portOf a), ⟨(r.stateAt a.val.val (.inl (W.source (portOf a)))).level, by
      have forestA : (BranchGraph W (r.stateAt a.val.val)).IsAcyclic :=
        forest.anti (branch_graph_mono W run.2 a.val.isLt.le)
      have hLe := installed_level_le_log2_card run a.val.val forestA
        (upper a.val.val a.val.isLt.le (W.source (portOf a)))
      omega⟩)
  have inj : Function.Injective map := by
    intro a b eq
    have sameSrc : W.source (portOf a) = W.source (portOf b) := congrArg Prod.fst eq
    have sameLev : (r.stateAt a.val.val (.inl (W.source (portOf a)))).level =
        (r.stateAt b.val.val (.inl (W.source (portOf b)))).level :=
      congrArg (fun x => x.2.val) eq
    obtain ⟨tA,evA⟩ := portSpec a
    obtain ⟨tB,evB⟩ := portSpec b
    rcases lt_trichotomy a.val.val b.val.val with lt | eqVal | gt
    · have strict := onePerLevel a.val.val b.val.val lt b.val.isLt (portOf a) (portOf b) tA tB sameSrc evA evB
      omega
    · exact Subtype.ext (Fin.ext eqVal)
    · have strict := onePerLevel b.val.val a.val.val gt a.val.isLt (portOf b) (portOf a) tB tA sameSrc.symm evB evA
      omega
  have : Fintype (ChangeRootSends r n) := by unfold ChangeRootSends; infer_instance
  have bound := Nat.card_le_card_of_injective map inj
  simpa [L,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_fin] using bound

omit [DecidableEq Node] [DecidableEq Port] in
private theorem physical_packets_split_counts
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :
    Nat.card (PhysicalPacketSends r n) ≤
      Nat.card (SearchPacketSends r n) + Nat.card (ChangeRootSends r n) := by
  classical
  let index : SearchPacketSends r n ⊕ ChangeRootSends r n → Fin n :=
    Sum.elim Subtype.val Subtype.val
  have splitPacket (a : PhysicalPacketSends r n) :
      ∃ c, index c = a.val := by
    obtain ⟨p,m,t,event⟩ := a.property
    by_cases routing : m = .changeRoot
    · exact ⟨.inr ⟨a.val,p,t,routing ▸ event⟩,rfl⟩
    · exact ⟨.inl ⟨a.val,p,m,t,event,routing⟩,rfl⟩
  let map (a : PhysicalPacketSends r n) := (splitPacket a).choose
  have injective : Function.Injective map := by
    intro a b same
    exact Subtype.ext ((splitPacket a).choose_spec.symm.trans
      ((congrArg index same).trans (splitPacket b).choose_spec))
  have : Fintype (SearchPacketSends r n) := by unfold SearchPacketSends; infer_instance
  have : Fintype (ChangeRootSends r n) := by unfold ChangeRootSends; infer_instance
  have result := Nat.card_le_card_of_injective map injective
  rwa [Nat.card_sum] at result

/-- Complete §15.5.6 `O(E + N log N)` bound across all seven GHS packet
classes (`Connect`, `Initiate`, `Test`, `Accept`, `Reject`, `Report`,
and `ChangeRoot`):
`≤ 5 * (N * ⌊log₂ N⌋) + N + 2 * (N - 1) + 2 * |Port|`. -/
theorem physical_packets_le_five_n_log_n [Fintype Port] [Fintype Node] [Nonempty Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n : Nat}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (upper : ∀ m ≤ n, ∀ x, (r.stateAt m (.inl x)).level ≤ completedLevels W r m x)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ k < n, ∀ i, ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue)
    (noDrop : ∀ m < n, ∀ x, (r.stateAt m (.inl x)).level ≤ (r.stateAt (m+1) (.inl x)).level)
    (strictInst : ∀ k < n, ∀ i p l f mode tail u,
      r.events.get? k = some (.internal i (),u) →
      (r.stateAt k (.inl i)).inbox = (p,.initiate l f mode) :: tail →
      (r.stateAt k (.inl i)).level < (r.stateAt (k+1) (.inl i)).level)
    (settled : ∀ a < n, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode),t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < n ∧
        r.events.get? d = some (.receive p (.initiate l f mode),u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (),v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p,.initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d,W.reverse p,.initiate l f mode) :: labels)
    (oneChangeRootPerLevel : ∀ a b, a < b → b < n → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot,t) →
      r.events.get? b = some (.send q .changeRoot,u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level) :
    Nat.card (PhysicalPacketSends r n) ≤
      5 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      Fintype.card Node + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port := by
  have hSearch := physical_search_packets_le_n_log_n W run onePort forest upper counts positive
    noDrop strictInst settled
  have hChange := changeRoot_sends_le_card_mul_log2_succ W run n forest upper oneChangeRootPerLevel
  have hSplit := physical_packets_split_counts r n
  have hMul : Fintype.card Node * (Nat.log 2 (Fintype.card Node) + 1) =
      Fintype.card Node * Nat.log 2 (Fintype.card Node) + Fintype.card Node :=
    Nat.mul_succ (Fintype.card Node) (Nat.log 2 (Fintype.card Node))
  omega


end DistributedAlgorithms.GHS.Protocol

