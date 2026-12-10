import DistributedAlgorithms.IOA.AsyncGHSWinningCountedReturns

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Every other Branch port at the latest searching installation
received a counted physical request and supplies an actual Report
return path to a later winning comparison in that epoch. -/
theorem WinningParentReportAt.searching_installation_branch_child_returns
    (run : r.IsExecution (network G)) {k p e}
    (winner : WinningParentReportAt r (G.source p) k)
    (installed : ParentInstallation G r k p) (searching : installed.mode = .searching)
    (owner : G.source e = G.source p) (other : e ≠ p)
    (marked : HasBranch (r.stateAt installed.installation) (G.source p) e)
    (counts : ∀ h < k, ProbeMessageInvariant G (r.stateAt h))
    (origins : ∀ actor h, h < k → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin G r actor h)) :
    ∃ a < k, ∃ d < k, ∃ origin : CountedDebitOrigin G r (G.source p) d,
      origin.epoch.requestSend = a ∧
      ReportReturnPath G r (G.target e) origin.debit.sentAt (G.source p) k := by
  let i := G.source p
  let j := installed.installation
  let level := (r.stateAt k (.inl i)).level
  obtain ⟨u,_,_,_,_,installation,_⟩ := installed.actual
  have head := (inbox_occurrences_erase G run i j).symm
  rw [installed.installedHead,searching,List.map_cons] at head
  have next : r.stateAt (j+1) = u := by simp only [j,Path.stateAt,installation]
  have queued :
      (e,Packet.initiate level installed.core .searching) ∈ (r.stateAt (j+1) (.inl i)).outbox := by
    rw [next,service_head_effect run.2 installation head]
    let s : State Port := {r.stateAt j (.inl i) with inbox := installed.deliveryLabels.map Prod.snd}
    have localMark : s.status e = .branch := marked
    have child := dispatch_initiate_stages_branch (G := G) (l := level) (f := installed.core)
      (mode := .searching) ((G.incident_exact _ _).mpr rfl) other localMark
    rw [owner] at child
    exact child
  have comparison := winner
  obtain ⟨_,_,t,_,event,_,_,_,_⟩ := comparison
  have part : Participates (process G i) (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 k _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  have absent : (e,Packet.initiate level installed.core .searching) ∉
      (r.stateAt k (.inl i)).outbox := fun present => List.not_mem_nil (move.2.2.2.2.1 ▸ present)
  obtain ⟨a,ja,ak,s,sent⟩ := outgoing_disappearance_has_send run installed.installedBeforeObservation
    queued absent
  have sameLevel := (metadata_preserved_without_installation run ak.le
    (fun h ah hk => installed.epoch h (ja.trans ah) hk)).2.1
  have request : CountedSearchSend (G := G) r i a :=
    ⟨e,level,installed.core,s,sent,owner,sameLevel⟩
  obtain ⟨d,dk,origin,originAt,path⟩ := winner.counted_send_in_search_epoch_has_return_path
    run installed searching request (Nat.lt_of_succ_le ja) ak counts origins
  have same := origin.epoch.sendEvent
  rw [originAt,sent] at same
  simp only [Option.some.injEq, Prod.mk.injEq, PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  obtain ⟨⟨port,_,_,_⟩,_⟩ := same
  rw [← port] at path
  exact ⟨a,ak,d,dk,origin,originAt,path⟩


end DistributedAlgorithms.GHS.Protocol

