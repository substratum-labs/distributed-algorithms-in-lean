import DistributedAlgorithms.IOA.AsyncGHSWinningReportSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSCountedSearchPhase

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem wake_keeps_nonsearching {s : State Port} {ports : List Port} {w : Port → Nat}
    (idle : s.phase ≠ .searching) : (wake ports w s).phase ≠ .searching := by
  unfold wake
  split
  · split <;> simp [select,emit]
  · exact idle

omit [DecidableEq Port] in
private theorem relay_keeps_nonsearching {s : State Port} (idle : s.phase ≠ .searching) :
    (relayReport s).phase ≠ .searching := by
  unfold relayReport
  split
  · split <;> simp [emit,idle]
  · exact idle

omit [DecidableEq Port] in
private theorem probe_keeps_nonsearching {s : State Port} {ports : List Port} {w : Port → Nat}
    (idle : s.phase ≠ .searching) : (probe ports w s).phase ≠ .searching := by
  unfold probe
  split
  · exact relay_keeps_nonsearching (s := {s with testing := none}) idle
  · exact idle

private theorem follow_keeps_nonsearching {s : State Port} (idle : s.phase ≠ .searching) :
    (followBest s).phase ≠ .searching := by
  unfold followBest
  split
  · exact idle
  · split <;> exact idle

private theorem dispatch_keeps_nonsearching_without_installation
    {s : State Port} {ports : List Port} {w : Port → Nat} {p : Port} {msg : Packet}
    (idle : s.phase ≠ .searching) (noInstall : ∀ l f mode, msg ≠ .initiate l f mode) :
    (dispatch ports w s p msg).phase ≠ .searching := by
  have waking := wake_keeps_nonsearching (ports := ports) (w := w) idle
  have rejected {s : State Port} (idle : s.phase ≠ .searching) :
      (rejectBasic s p).phase ≠ .searching := by
    unfold rejectBasic
    split <;> exact idle
  have updated {s : State Port} {v : Option Nat} (idle : s.phase ≠ .searching) :
      (updateBest s p v).phase ≠ .searching := by
    unfold updateBest
    split <;> exact idle
  cases msg with
  | initiate l f mode => exact (noInstall l f mode rfl).elim
  | connect l =>
    simp only [dispatch,receiveConnect]
    split
    · split <;> exact waking
    · split <;> exact waking
  | test l f =>
    simp only [dispatch,receiveTest]
    split
    · exact waking
    · split
      · exact waking
      · split
        · exact probe_keeps_nonsearching (rejected waking)
        · exact rejected waking
  | accept => exact relay_keeps_nonsearching (updated (s := {s with testing := none}) idle)
  | reject => exact probe_keeps_nonsearching (rejected idle)
  | report v =>
    simp only [dispatch,receiveReport]
    split
    · exact relay_keeps_nonsearching (updated (s := {s with reportsDue := s.reportsDue - 1}) idle)
    · split
      · exact follow_keeps_nonsearching idle
      · split
        · simp
        · exact idle
  | changeRoot => exact follow_keeps_nonsearching idle

theorem nonsearching_persists_without_installation
    (run : r.IsExecution (network G)) {i a b}
    (ordered : a ≤ b) (retained : NoInstallation r i a b)
    (idle : (r.stateAt a (.inl i)).phase ≠ .searching) :
    (r.stateAt b (.inl i)).phase ≠ .searching := by
  induction ordered with
  | refl => exact idle
  | @step k ak ih =>
    have earlier := ih (fun h ah hk => retained h ah (hk.trans (Nat.lt_succ_self k)))
    cases hit : r.events.get? k with
    | none => simpa only [Path.stateAt,hit] using earlier
    | some observed =>
      obtain ⟨event,t⟩ := observed
      have next : r.stateAt (k+1) = t := by simp only [Path.stateAt,hit]
      rw [next]
      have part := (run.2 k event t hit).2 (.inl i)
      unfold Participates at part
      split at part
      · rw [part]
        exact earlier
      · have step : localStep G i (r.stateAt k (.inl i)) event (t (.inl i)) := part
        cases event with
        | respond p result => exact result.elim
        | stop | receive => obtain ⟨_,effect⟩ := step; rw [effect]; exact earlier
        | send => obtain ⟨_,_,_,_,effect⟩ := step; rw [effect]; exact earlier
        | invoke p arg =>
          cases arg
          obtain ⟨_,effect⟩ := step
          rw [effect]
          by_cases stopped : (r.stateAt k (.inl i)).stopped = true
          · simpa [wakeInput,stopped] using earlier
          · simpa [wakeInput,stopped] using
              (wake_keeps_nonsearching (ports := G.incident i) (w := G.weight) earlier)
        | internal p arg =>
          cases arg
          obtain ⟨rfl,_,_,nonempty,_,_⟩ := step
          obtain ⟨⟨q,msg⟩,tail,head⟩ := List.exists_cons_of_ne_nil nonempty
          rw [service_head_effect run.2 hit head]
          exact dispatch_keeps_nonsearching_without_installation earlier
            (fun l f mode eq => retained k ak (Nat.lt_succ_self k) t q l f mode tail hit (eq ▸ head))

/-- Every counted searching send in the winning node's latest
searching epoch precedes its actual prior Report. At that zero-count
snapshot, the exact child return joins the winning comparison. -/
theorem WinningParentReportAt.counted_send_in_search_epoch_has_return_path
    (run : r.IsExecution (network G)) {k p a}
    (winner : WinningParentReportAt r (G.source p) k)
    (installed : ParentInstallation G r k p) (searching : installed.mode = .searching)
    (request : CountedSearchSend (G := G) r (G.source p) a)
    (afterInstallation : installed.installation < a) (beforeWin : a < k)
    (counts : ∀ h < k, ProbeMessageInvariant G (r.stateAt h))
    (origins : ∀ actor h, h < k → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin G r actor h)) :
    ∃ d < k, ∃ origin : CountedDebitOrigin G r (G.source p) d, origin.epoch.requestSend = a ∧
      ReportReturnPath G r (G.target origin.debit.port) origin.debit.sentAt (G.source p) k := by
  obtain ⟨b,bk,jb,q,value,t,source,sent,path⟩ :=
    winner.searching_epoch_has_prior_report run installed searching
  obtain ⟨edge,l,f,u,requestSent,owner,level⟩ := request
  have ready := sent_report_has_ready_minimum run sent
  have zero := ready.2.1
  rw [source] at zero
  have before : a < b := by
    by_contra! later
    have settled := ready.2.2.2.1
    rw [source] at settled
    have idle : (r.stateAt b (.inl (G.source p))).phase ≠ .searching := by rw [settled]; decide
    have cannotSearch := nonsearching_persists_without_installation run later
      (fun h bh ha => installed.epoch h (jb.trans_le bh) (ha.trans beforeWin)) idle
    exact cannotSearch (CountedSearchSend.sender_searching
      ⟨edge,l,f,u,requestSent,owner,level⟩ run)
  obtain ⟨d,db,origin,originAt,returned⟩ := path.prepend_counted_request run
    (fun h hb => counts h (hb.trans bk)) (fun actor h hb => origins actor h (hb.trans bk))
    zero requestSent owner level before
    (fun h after before => installed.epoch h
      ((Nat.succ_le_succ afterInstallation.le).trans after) (before.trans bk))
  have same := origin.epoch.sendEvent
  rw [originAt,requestSent] at same
  simp only [Option.some.injEq,Prod.mk.injEq,PointToPoint.Action.send.injEq,
    Packet.initiate.injEq] at same
  obtain ⟨⟨port,_,_,_⟩,_⟩ := same
  rw [port] at returned
  exact ⟨d,db.trans bk,origin,originAt,returned⟩


end DistributedAlgorithms.GHS.Protocol

