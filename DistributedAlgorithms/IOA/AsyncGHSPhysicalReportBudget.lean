import DistributedAlgorithms.IOA.AsyncGHSPhysicalInitiateRecurrence
import DistributedAlgorithms.IOA.AsyncGHSReciprocalParentTags

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- All physical Report send indices before state n. -/
def ReportSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // ∃ p value t, r.events.get? a.val = some (.send p (.report value),t)}

private theorem ParentInstallation.has_installation_origin {a p}
    (parent : ParentInstallation G r a p) :
    ∃ origin : InstallationOrigin G r parent.installation, origin.sentAt = parent.sentAt := by
  obtain ⟨_,v,delivery,target⟩ := inbox_occurrence_label_is_delivery G
    (parent.installedHead.symm ▸ List.mem_cons_self ..)
  obtain ⟨u,l,f,mode,tail,handler,head⟩ := parent.actual
  have output : r.events.get? parent.installation =
      some (.internal (G.target (G.reverse p)) (),u) := target.symm ▸ handler
  have installedHead' : inboxOccurrences G r (G.target (G.reverse p)) parent.installation =
      (parent.delivery,G.reverse (G.reverse p),
        .initiate (r.stateAt a (.inl (G.source p))).level parent.core parent.mode) ::
          parent.deliveryLabels := by
    rw [target,G.reverse_reverse]
    exact parent.installedHead
  exact ⟨⟨G.reverse p,_,parent.core,parent.mode,parent.sentAt,parent.delivery,
    parent.sentState,v,u,parent.deliveryLabels,parent.sent,delivery,output,installedHead',parent.ordinal⟩,rfl⟩

private theorem report_charges_separate_sends (run : r.IsExecution (network G))
    {n a b p q value weight t u}
    (one : r.events.get? a = some (.send p (.report value),t))
    (two : r.events.get? b = some (.send q (.report weight),u))
    (first : ParentInstallation G r a p) (second : ParentInstallation G r b q)
    (an : a < n) (bn : b < n)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (positive : ∀ i k, k < n → ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue)
    (sameSend : first.sentAt = second.sentAt) : a = b := by
  have portsEqual : p = q := by
    have same := PointToPoint.Action.send.inj
      (congrArg Prod.fst (Option.some.inj (first.sent.symm.trans (sameSend ▸ second.sent))))
    simpa only [G.reverse_reverse] using congrArg G.reverse same.1
  subst q
  obtain ⟨x,xIndex⟩ := first.has_installation_origin
  obtain ⟨y,yIndex⟩ := second.has_installation_origin
  have sameEpoch := x.same_send_same_service run y (xIndex.trans (sameSend.trans yIndex.symm))
  have impossible {a b v w s t} (firstEvent : r.events.get? a = some (.send p (.report v),s))
      (secondEvent : r.events.get? b = some (.send p (.report w),t))
      (aBeforeB : a < b) (bBeforeN : b < n) {j} (jBeforeA : j < a)
      (noInstall : NoInstallation r (G.source p) (j+1) b) : False := by
    have stable : NoInstallation r (G.source p) (a+1) b := by
      intro k after before t e l f mode tail event head
      exact noInstall k ((Nat.succ_le_succ jBeforeA.le).trans after) before t e l f mode tail event head
    obtain ⟨k,_,kb,zero,_,⟨debit⟩⟩ := repeated_report_without_installation_requires_zero_debit
      run firstEvent secondEvent aBeforeB rfl (fun k _ before => counts k (before.trans bBeforeN)) stable
    have raw := inbox_occurrences_erase G run (G.source p) k
    rw [debit.head,List.map_cons] at raw
    exact (Nat.ne_of_gt (positive _ _ (kb.trans bBeforeN)
      ⟨debit.port,debit.value,debit.serviceState,_,debit.serviceEvent,raw.symm,debit.nonparent⟩)) zero
  rcases lt_trichotomy a b with before | eq | after
  · exact (impossible one two before bn (sameEpoch ▸ first.installedBeforeObservation) second.epoch).elim
  · exact eq
  · exact (impossible two one after an (sameEpoch.symm ▸ second.installedBeforeObservation) first.epoch).elim

/-- Before any probe-accounting failure or zero debit in the prefix,
distinct physical Reports have distinct causal Initiate sends. -/
theorem physical_reports_le_physical_initiates
    (run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (positive : ∀ i k, k < n → ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue) :
    Nat.card (ReportSends r n) ≤ Nat.card (InitiateSends r n) := by
  classical
  let port (a : ReportSends r n) := a.property.choose
  let value (a : ReportSends r n) := a.property.choose_spec.choose
  let state (a : ReportSends r n) := a.property.choose_spec.choose_spec.choose
  have sent (a : ReportSends r n) :
      r.events.get? a.val.val = some (.send (port a) (.report (value a)),state a) :=
    a.property.choose_spec.choose_spec.choose_spec
  let installed (a : ReportSends r n) := Classical.choice
    (latest_parent_has_precise_initiate run (sent_report_uses_parent run (sent a)))
  let charge (a : ReportSends r n) : InitiateSends r n :=
    ⟨⟨(installed a).sentAt,((installed a).sendBeforeInstallation.trans
      (installed a).installedBeforeObservation).trans a.val.isLt⟩,_,_,_,_,_,(installed a).sent⟩
  apply Nat.card_le_card_of_injective charge
  intro a b eq
  exact Subtype.ext (Fin.ext (report_charges_separate_sends run (sent a) (sent b)
    (installed a) (installed b) a.val.isLt b.val.isLt counts positive (congrArg (fun j => j.val.val) eq)))

/-- With an acyclic Branch graph, exact probe accounting and no
earlier zero debit, physical Reports in the prefix are also bounded
by the number of vertices times the number of Branch edges. -/
theorem physical_reports_le_vertices_mul_branch_edges [Fintype Port] [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (positive : ∀ i k, k < n → ChildReportDebit r i k →
      0 < (r.stateAt k (.inl i)).reportsDue) :
    Nat.card (ReportSends r n) ≤ Fintype.card Node * (BranchGraph W (r.stateAt n)).edgeSet.ncard :=
  (physical_reports_le_physical_initiates run n counts positive).trans
    (physical_initiates_le_vertices_mul_branch_edges W run onePort n forest)


end DistributedAlgorithms.GHS.Protocol

