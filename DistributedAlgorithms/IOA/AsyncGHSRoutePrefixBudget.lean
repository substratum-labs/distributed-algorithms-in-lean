import DistributedAlgorithms.IOA.AsyncGHSRoutingCharge
import DistributedAlgorithms.IOA.AsyncGHSPhysicalSearchBudget

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

/-- A predecessor is either an initial charge or another action.
For an injective predecessor map, the initial charge and depth
identify the action. A positive rank that drops at each predecessor
bounds the number of possible depths. -/
private noncomputable def routingCoordinate {A B : Type}
    (prev : A → B ⊕ A) (rank : A → Nat)
    (lower : ∀ x y, prev x = .inr y → rank y < rank x) : A → B × Nat :=
  (measure rank).wf.fix (C := fun _ => B × Nat) fun x rec =>
    match atX : prev x with
    | .inl seed => (seed,0)
    | .inr y =>
      let coord := rec y (lower x y atX)
      (coord.1,coord.2+1)

private theorem routingCoordinate_step {A B : Type}
    (prev : A → B ⊕ A) (rank : A → Nat)
    (lower : ∀ x y, prev x = .inr y → rank y < rank x) (x : A) :
    routingCoordinate prev rank lower x =
      match prev x with
      | .inl seed => (seed,0)
      | .inr y => ((routingCoordinate prev rank lower y).1,
          (routingCoordinate prev rank lower y).2+1) := by
  conv_lhs => rw [routingCoordinate,WellFounded.fix_eq]
  split <;> simp_all only [routingCoordinate]

private theorem routing_count_le_seeds_mul_rank {A B : Type} [Finite B]
    (prev : A → B ⊕ A) (injective : Function.Injective prev) (rank : A → Nat)
    (lower : ∀ x y, prev x = .inr y → rank y < rank x)
    {bound : Nat} (positive : ∀ x, 0 < rank x) (bounded : ∀ x, rank x ≤ bound) :
    Nat.card A ≤ Nat.card B * bound := by
  let coord := routingCoordinate prev rank lower
  have depth (x : A) : (coord x).2 < rank x := by
    refine (measure rank).wf.induction (C := fun x => (coord x).2 < rank x) x ?_
    intro x ih
    have shape := routingCoordinate_step prev rank lower x
    cases step : prev x with
    | inl seed =>
      rw [step] at shape
      change coord x = (seed,0) at shape
      rw [shape]
      exact positive x
    | inr y =>
      rw [step] at shape
      change coord x = ((coord y).1,(coord y).2+1) at shape
      rw [shape]
      exact (Nat.succ_le_of_lt (ih y (lower x y step))).trans_lt (lower x y step)
  have coordInjective : Function.Injective coord := by
    intro x
    refine (measure rank).wf.induction (C := fun x => ∀ y, coord x = coord y → x = y) x ?_
    intro x ih y same
    have shapeX := routingCoordinate_step prev rank lower x
    have shapeY := routingCoordinate_step prev rank lower y
    cases leftStep : prev x <;> cases rightStep : prev y <;>
      rw [leftStep] at shapeX <;> rw [rightStep] at shapeY
    · have equal := shapeX.symm.trans (same.trans shapeY)
      exact injective (leftStep.trans ((congrArg Sum.inl (congrArg Prod.fst equal)).trans rightStep.symm))
    · have equal := congrArg Prod.snd (shapeX.symm.trans (same.trans shapeY))
      simp at equal
    · have equal := congrArg Prod.snd (shapeX.symm.trans (same.trans shapeY))
      simp at equal
    · rename_i u v
      have equal := shapeX.symm.trans (same.trans shapeY)
      have samePair : ((coord u).1,(coord u).2+1) = ((coord v).1,(coord v).2+1) := equal
      obtain ⟨sameRoot,sameDepth⟩ := Prod.mk.inj samePair
      have equalParents : coord u = coord v :=
        Prod.ext sameRoot (Nat.add_right_cancel sameDepth)
      have sameParent := ih u (lower x u leftStep) v equalParents
      exact injective (leftStep.trans ((congrArg Sum.inr sameParent).trans rightStep.symm))
  let charge (x : A) : B × Fin bound :=
    ((coord x).1,⟨(coord x).2,(depth x).trans_le (bounded x)⟩)
  have unpack (x : A) : ((charge x).1,(charge x).2.val) = coord x := rfl
  have distinct : Function.Injective charge := by
    intro x y same
    exact coordInjective ((unpack x).symm.trans (same ▸ unpack y))
  have count := Nat.card_le_card_of_injective charge distinct
  rwa [Nat.card_prod,Nat.card_fin] at count

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The indices of physical ChangeRoot transmissions before state n. -/
def ChangeRootSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ p t, r.events.get? a.val = some (.send p .changeRoot,t)}

/-- A routed message whose actual consumed input came from the
same edge in the opposite direction. -/
def BacktrackingChangeRootSends (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : ChangeRootSends r n // ∃ origin : PhysicalChangeRootOrigin G r a.val.val,
    origin.input.packet = .changeRoot ∧ origin.input.wire = G.reverse origin.port}

private abbrev RouteSeeds (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  ReportSends r n ⊕ BacktrackingChangeRootSends G r n

private def RouteChargeSpec
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} {n : Nat}
    (a : ChangeRootSends r n) (origin : PhysicalChangeRootOrigin G r a.val.val)
    (next : RouteSeeds G r n ⊕ ChangeRootSends r n) : Prop :=
  match next with
  | .inl (.inl report) =>
    origin.input.packet ≠ .changeRoot ∧ origin.input.sentAt = report.val.val
  | .inl (.inr restart) => restart.val = a
  | .inr earlier => origin.input.sentAt = earlier.val.val ∧
      origin.input.wire ≠ G.reverse origin.port

private theorem route_seed_or_predecessor
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)} (n : Nat)
    (a : ChangeRootSends r n) (origin : PhysicalChangeRootOrigin G r a.val.val) :
    ∃ next, RouteChargeSpec a origin next := by
  have before := (origin.inputBefore.trans origin.stagedBefore).trans a.val.isLt
  rcases origin.inputKind with change | ⟨value,report⟩
  · by_cases reverse : origin.input.wire = G.reverse origin.port
    · exact ⟨.inl (.inr ⟨a,origin,change,reverse⟩),rfl⟩
    · let input : ChangeRootSends r n :=
        ⟨⟨origin.input.sentAt,before⟩,_,_,change ▸ origin.input.sent⟩
      exact ⟨.inr input,by exact ⟨rfl,reverse⟩⟩
  · let input : ReportSends r n :=
      ⟨⟨origin.input.sentAt,before⟩,_,value,_,report ▸ origin.input.sent⟩
    exact ⟨.inl (.inl input),by exact ⟨by simp [report],rfl⟩⟩

/-- Cut each physical ChangeRoot route when it actually backtracks.
The remaining forward segments consume rank strictly in the observed
forest. Every segment has a distinct Report or backtracking send as
its seed, and at most one route of each possible depth. -/
theorem physical_changeRoot_le_nodes_sub_one_mul_report_and_backtracking
    [Fintype Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    Nat.card (ChangeRootSends r n) ≤
      (Nat.card (ReportSends r n) + Nat.card (BacktrackingChangeRootSends W.toLinks r n)) *
        (Fintype.card Node - 1) := by
  classical
  let H := BranchGraph W (r.stateAt n)
  let origin (a : ChangeRootSends r n) : PhysicalChangeRootOrigin W.toLinks r a.val.val :=
    Exists.choose (physical_changeRoot_has_exact_input run a.property.choose_spec.choose_spec)
  let prev (a : ChangeRootSends r n) := (route_seed_or_predecessor n a (origin a)).choose
  have specification (a : ChangeRootSends r n) : RouteChargeSpec a (origin a) (prev a) :=
    (route_seed_or_predecessor n a (origin a)).choose_spec
  have injective : Function.Injective prev := by
    intro a b same
    have first := specification a
    have second := specification b
    unfold RouteChargeSpec at first second
    cases kind : prev a with
    | inl seed =>
      have other := same.symm.trans kind
      rw [kind] at first
      rw [other] at second
      cases seed with
      | inl report =>
        exact Subtype.ext (Fin.ext (changeRoot_sends_with_same_input_are_equal run (origin a) (origin b)
          (first.2.trans second.2.symm)))
      | inr restart => exact first.symm.trans second
    | inr prior =>
      have other := same.symm.trans kind
      rw [kind] at first
      rw [other] at second
      exact Subtype.ext (Fin.ext (changeRoot_sends_with_same_input_are_equal run (origin a) (origin b)
        (first.1.trans second.1.symm)))
  let rank (a : ChangeRootSends r n) :=
    (relaySourceSide H (W.source (origin a).port) (W.target (origin a).port)).ncard
  have onEdge (a : ChangeRootSends r n) : H.Adj (W.source (origin a).port) (W.target (origin a).port) :=
    Or.inl ⟨_,rfl,rfl,branch_persists run.2 a.val.isLt.le
      (sent_changeRoot_uses_current_best run (origin a).sent).2⟩
  have lower (a b : ChangeRootSends r n) (step : prev a = .inr b) : rank b < rank a := by
    have data := specification a
    unfold RouteChargeSpec at data
    rw [step] at data
    have atB := (origin a).input.sent
    rw [data.1] at atB
    have inputPort := (PointToPoint.Action.send.inj (congrArg Prod.fst
      (Option.some.inj (atB.symm.trans (origin b).sent)))).1
    have meets : W.target (origin b).port = W.source (origin a).port :=
      inputPort ▸ (origin a).atSource
    have nonreturn : W.source (origin b).port ≠ W.target (origin a).port := by
      intro so
      have ends : (origin b).port = W.reverse (origin a).port :=
        onePort (so.trans (W.source_reverse _).symm) (meets.trans (W.target_reverse _).symm)
      exact data.2 (inputPort.trans ends)
    have link : H.Adj (W.target (origin b).port) (W.target (origin a).port) := meets.symm ▸ onEdge a
    have grows := relaySourceSide_card_lt H forest (onEdge b) link nonreturn
    simpa only [rank,meets] using grows
  have positive (a : ChangeRootSends r n) : 0 < rank a := by
    have member : W.source (origin a).port ∈ relaySourceSide H
        (W.source (origin a).port) (W.target (origin a).port) := Reachable.refl _
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,member⟩
  have bounded (a : ChangeRootSends r n) : rank a ≤ Fintype.card Node - 1 := by
    let side := relaySourceSide H (W.source (origin a).port) (W.target (origin a).port)
    have excluded : W.target (origin a).port ∉ side :=
      isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) (onEdge a))
    have proper : side ⊂ Set.univ :=
      ⟨Set.subset_univ _,fun includes => excluded (includes (Set.mem_univ _))⟩
    have card := Set.ncard_lt_ncard proper
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at card
    exact Nat.le_sub_one_of_lt card
  have : Finite (ReportSends r n) := inferInstanceAs
    (Finite {a : Fin n // ∃ p value t, r.events.get? a.val = some (.send p (.report value),t)})
  have : Finite (ChangeRootSends r n) := inferInstanceAs
    (Finite {a : Fin n // ∃ p t, r.events.get? a.val = some (.send p .changeRoot,t)})
  have : Finite (BacktrackingChangeRootSends W.toLinks r n) := by
    unfold BacktrackingChangeRootSends
    infer_instance
  have : Finite (RouteSeeds W.toLinks r n) := by
    have := Fintype.ofFinite (ReportSends r n)
    have := Fintype.ofFinite (BacktrackingChangeRootSends W.toLinks r n)
    infer_instance
  have bound := routing_count_le_seeds_mul_rank prev injective rank lower positive bounded
  rw [show RouteSeeds W.toLinks r n = (ReportSends r n ⊕ BacktrackingChangeRootSends W.toLinks r n) from rfl,
    Nat.card_sum] at bound
  exact bound

theorem physical_changeRoot_le_nodes_mul_report_and_backtracking
    [Fintype Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    Nat.card (ChangeRootSends r n) ≤
      (Nat.card (ReportSends r n) + Nat.card (BacktrackingChangeRootSends W.toLinks r n)) *
        Fintype.card Node :=
  (physical_changeRoot_le_nodes_sub_one_mul_report_and_backtracking W run onePort n forest).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- Every actual physical transmission in the finite prefix. -/
def PhysicalPacketSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ p m t, r.events.get? a.val = some (.send p m,t)}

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

/-- All seven packet constructors have a single prefix bound when
the observed Branch graph is acyclic. For routing, the bound retains
the exact number of actual backtracking transmissions as a parameter. -/
theorem physical_packets_le_budget_with_backtracking [Fintype Port] [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ i k, k < n → ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue) :
    let B := (BranchGraph W (r.stateAt n)).edgeSet.ncard
    let N := Fintype.card Node
    let R := Nat.card (BacktrackingChangeRootSends W.toLinks r n)
    Nat.card (PhysicalPacketSends r n) ≤
      4*(N*B) + 2*B + 2*Fintype.card Port + (N*B+R)*N := by
  dsimp only
  have search := physical_search_packets_le_forest_budget W run onePort n forest counts positive
  have report := physical_reports_le_vertices_mul_branch_edges W run onePort n forest counts positive
  have routing := physical_changeRoot_le_nodes_mul_report_and_backtracking W run onePort n forest
  have boundedRouting := routing.trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right report (Nat.card (BacktrackingChangeRootSends W.toLinks r n))))
  exact (physical_packets_split_counts r n).trans (Nat.add_le_add search boundedRouting)


end DistributedAlgorithms.GHS.Protocol

