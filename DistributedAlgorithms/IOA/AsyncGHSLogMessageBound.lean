import DistributedAlgorithms.IOA.AsyncGHSLevelBound
import DistributedAlgorithms.IOA.AsyncGHSPhysicalSearchBudget

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- All physical internal `Initiate` installations in a prefix of length `n`. -/
def InitiateInstallations (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {k : Fin n // ∃ i p l f mode tail u,
    r.events.get? k.val = some (.internal i (),u) ∧
    (r.stateAt k.val (.inl i)).inbox = (p,.initiate l f mode) :: tail}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem monotone_level_le {i : Node} {a b : Nat} (ordered : a ≤ b)
    (noDrop : ∀ m, a ≤ m → m < b →
      (r.stateAt m (.inl i)).level ≤ (r.stateAt (m+1) (.inl i)).level) :
    (r.stateAt a (.inl i)).level ≤ (r.stateAt b (.inl i)).level := by
  induction ordered with
  | refl => exact le_rfl
  | @step h ah ih =>
      exact (ih (fun m am mh => noDrop m am (mh.trans (Nat.lt_succ_self h)))).trans
        (noDrop h ah (Nat.lt_succ_self h))

/-- Exact §15.5.6 logarithmic installation bound: in any prefix of length `n`
with Branch forestness, `BoundaryCertificate.upper`, monotone installed
levels, and strictly increasing `Initiate` installations, the total number
of `Initiate` installations across all nodes is at most
`Fintype.card Node * Nat.log 2 (Fintype.card Node)`. -/
theorem initiate_installations_le_card_mul_log2 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) (n : Nat)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (upper : ∀ m ≤ n, ∀ x, (r.stateAt m (.inl x)).level ≤ completedLevels W r m x)
    (noDrop : ∀ m < n, ∀ x, (r.stateAt m (.inl x)).level ≤ (r.stateAt (m+1) (.inl x)).level)
    (strictInst : ∀ k < n, ∀ i p l f mode tail u,
      r.events.get? k = some (.internal i (),u) →
      (r.stateAt k (.inl i)).inbox = (p,.initiate l f mode) :: tail →
      (r.stateAt k (.inl i)).level < (r.stateAt (k+1) (.inl i)).level) :
    Nat.card (InitiateInstallations r n) ≤
      Fintype.card Node * Nat.log 2 (Fintype.card Node) := by
  classical
  let L := Nat.log 2 (Fintype.card Node)
  let actor (k : InitiateInstallations r n) : Node := k.property.choose
  have actorSpec (k : InitiateInstallations r n) :
      ∃ p l f mode tail u,
        r.events.get? k.val.val = some (.internal (actor k) (),u) ∧
        (r.stateAt k.val.val (.inl (actor k))).inbox = (p,.initiate l f mode) :: tail :=
    k.property.choose_spec
  have posAfter (k : InitiateInstallations r n) :
      0 < (r.stateAt (k.val.val + 1) (.inl (actor k))).level := by
    obtain ⟨p,l,f,mode,tail,u,ev,head⟩ := actorSpec k
    have lt := strictInst k.val.val k.val.isLt (actor k) p l f mode tail u ev head
    omega
  have leLog (k : InitiateInstallations r n) :
      (r.stateAt (k.val.val + 1) (.inl (actor k))).level ≤ L := by
    have forestK : (BranchGraph W (r.stateAt (k.val.val + 1))).IsAcyclic :=
      forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt k.val.isLt))
    exact installed_level_le_log2_card run (k.val.val + 1) forestK
      (upper (k.val.val + 1) (Nat.succ_le_of_lt k.val.isLt) (actor k))
  let map (k : InitiateInstallations r n) : Node × Fin L :=
    (actor k, ⟨(r.stateAt (k.val.val + 1) (.inl (actor k))).level - 1, by
      have h1 := posAfter k
      have h2 := leLog k
      omega⟩)
  have inj : Function.Injective map := by
    intro a b eq
    have sameNode : actor a = actor b := congrArg Prod.fst eq
    have sameIdx : (r.stateAt (a.val.val + 1) (.inl (actor a))).level - 1 =
        (r.stateAt (b.val.val + 1) (.inl (actor b))).level - 1 :=
      congrArg (fun x => x.2.val) eq
    have hPosA := posAfter a
    have hPosB := posAfter b
    have sameLev : (r.stateAt (a.val.val + 1) (.inl (actor a))).level =
        (r.stateAt (b.val.val + 1) (.inl (actor b))).level := by omega
    rcases lt_trichotomy a.val.val b.val.val with lt | eqVal | gt
    · obtain ⟨p,l,f,mode,tail,u,evB,headB⟩ := actorSpec b
      have hMono : (r.stateAt (a.val.val + 1) (.inl (actor b))).level ≤
          (r.stateAt b.val.val (.inl (actor b))).level :=
        monotone_level_le (Nat.succ_le_of_lt lt)
          (fun m _ mb => noDrop m (mb.trans b.val.isLt) (actor b))
      have hStrict := strictInst b.val.val b.val.isLt (actor b) p l f mode tail u evB headB
      rw [sameNode] at sameLev
      omega
    · exact Subtype.ext (Fin.ext eqVal)
    · obtain ⟨p,l,f,mode,tail,u,evA,headA⟩ := actorSpec a
      have hMono : (r.stateAt (b.val.val + 1) (.inl (actor a))).level ≤
          (r.stateAt a.val.val (.inl (actor a))).level :=
        monotone_level_le (Nat.succ_le_of_lt gt)
          (fun m _ ma => noDrop m (ma.trans a.val.isLt) (actor a))
      have hStrict := strictInst a.val.val a.val.isLt (actor a) p l f mode tail u evA headA
      rw [← sameNode] at sameLev
      omega
  have : Fintype (InitiateInstallations r n) := by unfold InitiateInstallations; infer_instance
  have bound := Nat.card_le_card_of_injective map inj
  simpa [L,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_fin] using bound

/-- Combining any `InitiateSends` bound `K` with the existing Connect,
Report, Test, and TestReply budgets yields the exact §15.5.6 linear-in-`K`
plus `2 * |Port| + 2 * (N - 1)` bound on all six non-ChangeRoot packet
classes. -/
theorem physical_search_packets_le_of_initiate_bound [Fintype Port] [Fintype Node] [Nonempty Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n K : Nat}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ k < n, ∀ i, ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue)
    (initBound : Nat.card (InitiateSends r n) ≤ K) :
    Nat.card (SearchPacketSends r n) ≤
      4 * K + 2 * (Fintype.card Node - 1) + 2 * Fintype.card Port := by
  have cB := connect_sends_le_twice_vertex_sub_one_of_acyclic W run onePort forest
  have rB := physical_reports_le_physical_initiates run n counts (fun i k hk => positive k hk i)
  have tB := physical_tests_le_initiates_add_ports run n counts
  have hPort : Nat.card Port = Fintype.card Port := Nat.card_eq_fintype_card
  have trB := physical_test_replies_le_physical_tests run n counts
  have sumB : Nat.card (SearchPacketSends r n) ≤
      Nat.card (ConnectSends r n) + Nat.card (InitiateSends r n) +
      Nat.card (TestSends r n) + Nat.card (TestReplySends r n) + Nat.card (ReportSends r n) := by
    classical
    have classified (a : SearchPacketSends r n) :
        ∃ c : ConnectSends r n ⊕ InitiateSends r n ⊕ TestSends r n ⊕ TestReplySends r n ⊕ ReportSends r n,
          (match c with
           | .inl x => x.val
           | .inr (.inl x) => x.val
           | .inr (.inr (.inl x)) => x.val
           | .inr (.inr (.inr (.inl x))) => x.val
           | .inr (.inr (.inr (.inr x))) => x.val) = a.val := by
      obtain ⟨p,m,t,event,kind⟩ := a.property
      cases m with
      | connect l => exact ⟨.inl ⟨a.val,p,l,t,event⟩,rfl⟩
      | initiate l f mode => exact ⟨.inr (.inl ⟨a.val,p,l,f,mode,t,event⟩),rfl⟩
      | test l f => exact ⟨.inr (.inr (.inl ⟨a.val,p,l,f,t,event⟩)),rfl⟩
      | accept => exact ⟨.inr (.inr (.inr (.inl ⟨a.val,p,.accept,t,event⟩))),rfl⟩
      | reject => exact ⟨.inr (.inr (.inr (.inl ⟨a.val,p,.reject,t,event⟩))),rfl⟩
      | report v => exact ⟨.inr (.inr (.inr (.inr ⟨a.val,p,v,t,event⟩))),rfl⟩
      | changeRoot => exact (kind rfl).elim
    let idx : ConnectSends r n ⊕ InitiateSends r n ⊕ TestSends r n ⊕ TestReplySends r n ⊕ ReportSends r n → Fin n
      | .inl x => x.val
      | .inr (.inl x) => x.val
      | .inr (.inr (.inl x)) => x.val
      | .inr (.inr (.inr (.inl x))) => x.val
      | .inr (.inr (.inr (.inr x))) => x.val
    let map (a : SearchPacketSends r n) := (classified a).choose
    have inj : Function.Injective map := by
      intro a b eq
      exact Subtype.ext ((classified a).choose_spec.symm.trans
        ((congrArg idx eq).trans (classified b).choose_spec))
    have : Fintype (ConnectSends r n) := by unfold ConnectSends; infer_instance
    have := Fintype.ofFinite (InitiateSends r n)
    have : Fintype (TestSends r n) := by unfold TestSends; infer_instance
    have : Fintype (TestReplySends r n) := by unfold TestReplySends; infer_instance
    have : Fintype (ReportSends r n) := by unfold ReportSends; infer_instance
    have bounded := Nat.card_le_card_of_injective map inj
    simp only [Nat.card_sum] at bounded
    omega
  omega


/-- If every physical `Initiate` sent before `n` is delivered and
installed before `n` (with its FIFO wire-occurrence match at the inbox
head), then `Nat.card (InitiateSends r n) ≤ Nat.card (InitiateInstallations r n)`. -/
theorem initiate_sends_le_initiate_installations
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} {n : Nat}
    (settled : ∀ a < n, ∀ p l f mode t,
      r.events.get? a = some (.send p (.initiate l f mode),t) →
      ∃ d k u v tail labels, a < d ∧ d < k ∧ k < n ∧
        r.events.get? d = some (.receive p (.initiate l f mode),u) ∧
        WireOccurrenceMatch r p a d ∧
        r.events.get? k = some (.internal (W.target p) (),v) ∧
        (r.stateAt k (.inl (W.target p))).inbox = (W.reverse p,.initiate l f mode) :: tail ∧
        inboxOccurrences W.toLinks r (W.target p) k =
          (d,W.reverse p,.initiate l f mode) :: labels) :
    Nat.card (InitiateSends r n) ≤ Nat.card (InitiateInstallations r n) := by
  classical
  have toInst (a : InitiateSends r n) :
      ∃ k : InitiateInstallations r n,
        ∃ p l f mode t d u v labels,
          r.events.get? a.val.val = some (.send p (.initiate l f mode),t) ∧
          r.events.get? d = some (.receive p (.initiate l f mode),u) ∧
          WireOccurrenceMatch r p a.val.val d ∧
          r.events.get? k.val.val = some (.internal (W.target p) (),v) ∧
          inboxOccurrences W.toLinks r (W.target p) k.val.val =
            (d,W.reverse p,.initiate l f mode) :: labels := by
    obtain ⟨p,l,f,mode,t,sent⟩ := a.property
    obtain ⟨d,k,u,v,tail,labels,_,_,kLtN,recv,ord,kEv,kHead,kOcc⟩ :=
      settled a.val.val a.val.isLt p l f mode t sent
    exact ⟨⟨⟨k,kLtN⟩,W.target p,W.reverse p,l,f,mode,tail,v,kEv,kHead⟩,
      p,l,f,mode,t,d,u,v,labels,sent,recv,ord,kEv,kOcc⟩
  let map (a : InitiateSends r n) : InitiateInstallations r n := (toInst a).choose
  have inj : Function.Injective map := by
    intro a b eq
    obtain ⟨p1,l1,f1,m1,t1,d1,u1,v1,labels1,sent1,_,ord1,ev1,occ1⟩ := (toInst a).choose_spec
    obtain ⟨p2,l2,f2,m2,t2,d2,u2,v2,labels2,sent2,_,ord2,ev2,occ2⟩ := (toInst b).choose_spec
    have sameK : (map a).val.val = (map b).val.val := congrArg (fun x => x.val.val) eq
    rw [← sameK] at ev2 occ2
    have sameTarget : W.target p1 = W.target p2 :=
      (PointToPoint.Action.internal.inj (Prod.mk.inj (Option.some.inj (ev1.symm.trans ev2))).1).1
    rw [← sameTarget] at occ2
    have headEq := List.cons.inj (occ1.symm.trans occ2) |>.1
    have sameD : d1 = d2 := (Prod.mk.inj headEq).1
    have sameRev : W.reverse p1 = W.reverse p2 := (Prod.mk.inj (Prod.mk.inj headEq).2).1
    have sameP : p1 = p2 := by
      have h := congrArg W.reverse sameRev
      rwa [W.toLinks.reverse_reverse,W.toLinks.reverse_reverse] at h
    subst sameP sameD
    exact Subtype.ext (Fin.ext (wire_occurrence_send_unique sent1 sent2 ord1 ord2))
  have : Fintype (InitiateInstallations r n) := by unfold InitiateInstallations; infer_instance
  exact Nat.card_le_card_of_injective map inj

/-- End-to-end §15.5.6 `O(E + N log N)` bound on all six non-ChangeRoot
packet classes (`Connect`, `Initiate`, `Test`, `Accept`, `Reject`,
`Report`) for any forest prefix where all sent `Initiate`s are installed
and every `Initiate` installation strictly increases the receiver's
certified installed level:
`≤ 4 * N * ⌊log₂ N⌋ + 2 * (N - 1) + 2 * |Port|`. -/
theorem physical_search_packets_le_n_log_n [Fintype Port] [Fintype Node] [Nonempty Node]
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
          (d,W.reverse p,.initiate l f mode) :: labels) :
    Nat.card (SearchPacketSends r n) ≤
      4 * (Fintype.card Node * Nat.log 2 (Fintype.card Node)) +
      2 * (Fintype.card Node - 1) + 2 * Fintype.card Port :=
  physical_search_packets_le_of_initiate_bound W run onePort forest counts positive
    ((initiate_sends_le_initiate_installations W settled).trans
      (initiate_installations_le_card_mul_log2 run n forest upper noDrop strictInst))


end DistributedAlgorithms.GHS.Protocol

