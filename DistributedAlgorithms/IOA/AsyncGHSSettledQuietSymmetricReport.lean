import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMasterV2
import DistributedAlgorithms.IOA.AsyncGHSSettledSnapshotCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [Countable Node] [Countable Port] in
private theorem certified_excludes_zero_debit
    (run : r.IsExecution (network W.toLinks))
    (certified : ∀ k, BoundaryCertificate W r k)
    {k x} (zero : (r.stateAt k (.inl x)).reportsDue = 0)
    (debit : ReportDebitOccurrence W.toLinks r x k) : False := by
  have erased := inbox_occurrences_erase W.toLinks run x k
  rw [debit.head, List.map_cons] at erased
  have child : ChildReportDebit r x k :=
    ⟨debit.port, debit.value, debit.serviceState, _, debit.serviceEvent, erased.symm, debit.nonparent⟩
  have pos := counted_origins_exclude_zero_debit run
    (fun m _ => (certified m).counts)
    (fun y m _ h => (certified m).origins y h)
    child
  exact Nat.ne_of_gt pos zero

omit [Countable Node] [Countable Port] in
private theorem reported_minimum_eq_of_certified
    (run : r.IsExecution (network W.toLinks))
    (certified : ∀ k, BoundaryCertificate W r k)
    {a b p v t}
    (sent : r.events.get? a = some (.send p (.report v), t))
    (ordered : a ≤ b)
    (stable : NoInstallation r (W.source p) (a + 1) b) :
    (r.stateAt b (.inl (W.source p))).bestWeight = v := by
  rcases reported_minimum_retained_or_zero_debit run sent ordered stable
      (fun k _ _ => (certified k).counts) with eq | ⟨k, _, _, zero, ⟨debit⟩⟩
  · exact eq
  · exact (certified_excludes_zero_debit run certified zero debit).elim

private theorem improves_both_false_eq {a b : Option Nat}
    (h1 : improves a b = false) (h2 : improves b a = false) : a = b := by
  cases a <;> cases b <;> simp [improves] at h1 h2 ⊢
  omega

/-- Reduction of the non-winning parent-`Report` arm in
`fair_execution_connected_or_settled_quiet_master_v2`.

When `W.target core` services `W.source core`'s `Report w` as a non-deferring
parent report at `j'` (`birth < j < s < d' < j' < n`) with
`improves bestWeight w = false` and at least one finite weight:
1. If `W.target core`'s latest `ParentInstallation` on `W.reverse core` was
   `.settled`, then there is an actual `SettledAbsorption` before `j'` inside
   `i`'s component.
2. If it was `.searching`, then `W.target core` sent its own `Report v_tgt`
   on `W.reverse core` at `a_tgt` (`birth < a_tgt < j'`), with
   `bestWeight at j' = v_tgt`, and that report is serviced at `W.source core`
   at some `j''` (`birth < j'' < n`):
   - either `j'' < j` (early service before `W.source core` installs `core`),
   - or `j < j''` and `W.source core` wins (`improves w v_tgt = true`),
     collapsing via the preceding GHS lemma into the same three strict-rank / `bestHop`
     obstructions,
   - or `j < j''` and both endpoints report the **same** finite weight
     (`w = some wt ∧ v_tgt = some wt`). -/
theorem settled_quiet_nonwinning_parent_report_reduces
    (fair : r.IsFairExecution (tasks W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i core birth a d j v ltail s d' j' w z u'}
    (cw : LogicalParticipationCore W r n i core birth)
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m, t))
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m, t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (certified : ∀ k, BoundaryCertificate W r k)
    (deferred : ∀ x e m, (e, m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (unmarked : ¬ ∃ q, (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) ∧
      HasBranch (r.stateAt n) (W.source q) q)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (allSettled : ∀ x, (CompletedJoinGraph W r n).Reachable i x →
      (r.stateAt n (.inl x)).phase = .settled)
    (ba : birth < a) (ad : a < d) (dj : d < j)
    (js : j < s) (sd' : s < d') (d'j' : d' < j') (j'n : j' < n)
    (evJ : r.events.get? j = some (.internal (W.source core) (), v))
    (headOccJ : inboxOccurrences W.toLinks r (W.source core) j =
      (d, core, .initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
        (W.weight core) .searching) :: ltail)
    (steady : NoInstallation r (W.source core) (j + 1) n)
    (sentRep : r.events.get? s = some (.send core (.report w), z))
    (evJ' : r.events.get? j' = some (.internal (W.target core) (), u'))
    (parEq : (r.stateAt j' (.inl (W.target core))).parent = some (W.reverse core))
    (notSearch : (r.stateAt j' (.inl (W.target core))).phase ≠ .searching)
    (notWins : improves (r.stateAt j' (.inl (W.target core))).bestWeight w = false)
    (someFin : ∃ wt, w = some wt ∨ (r.stateAt j' (.inl (W.target core))).bestWeight = some wt) :
    (∃ r1 e', j < r1 ∧ r1 < n ∧
      JoinCompletedAt W.toLinks r e' r1 ∧
      ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
      (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
      ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
       (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
        completedLevels W r r1 (W.source e') < completedLevels W r n i))) ∨
    (∃ p' j'' u'' tail'', j < j'' ∧ j'' < n ∧
      r.events.get? j'' = some (.internal (W.target p') (), u'') ∧
      (r.stateAt j'' (.inl (W.target p'))).inbox = (W.reverse p', .changeRoot) :: tail'' ∧
      (r.stateAt j'' (.inl (W.target p'))).bestHop = none ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p')) ∨
    (∃ x j'' q u'', j < j'' ∧ j'' < n ∧
      r.events.get? j'' = some (.internal x (), u'') ∧
      (r.stateAt j'' (.inl x)).bestHop = some q ∧
      (r.stateAt j'' (.inl x)).status q = .rejected ∧
      (CompletedJoinGraph W r n).Reachable i x) ∨
    (∃ e_abs stage f, stage < j' ∧
      Nonempty (SettledAbsorption W.toLinks r e_abs stage
        (r.stateAt j' (.inl (W.target core))).level f) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e_abs)) ∨
    (∃ a_tgt d'' j'' v_tgt z_tgt rx'' u'' tail'',
      birth < a_tgt ∧ a_tgt < d'' ∧ d'' < j'' ∧ j'' < j ∧
      r.events.get? a_tgt = some (.send (W.reverse core) (.report v_tgt), z_tgt) ∧
      r.events.get? d'' = some (.receive (W.reverse core) (.report v_tgt), rx'') ∧
      r.events.get? j'' = some (.internal (W.source core) (), u'') ∧
      (r.stateAt j'' (.inl (W.source core))).inbox = (core, .report v_tgt) :: tail'' ∧
      (r.stateAt j' (.inl (W.target core))).bestWeight = v_tgt) ∨
    (∃ wt a_tgt z_tgt, birth < a_tgt ∧ a_tgt < j' ∧
      r.events.get? a_tgt = some (.send (W.reverse core) (.report (some wt)), z_tgt) ∧
      w = some wt ∧ (r.stateAt j' (.inl (W.target core))).bestWeight = some wt) := by
  have reachSrc : (CompletedJoinGraph W r n).Reachable i (W.source core) := cw.attached
  have reachTgt : (CompletedJoinGraph W r n).Reachable i (W.target core) :=
    cw.attached.trans (cw.origin.edge_after cw.earlier).reachable
  have birthLtJ : birth < j := (ba.trans ad).trans dj
  obtain ⟨installed⟩ := latest_parent_has_precise_initiate fair.1 (W.source_reverse core ▸ parEq)
  cases hmode : installed.mode with
  | settled =>
    have linkedJ' : InitiatesUseCompletedLinks W r j' :=
      fun k _ p l f m t hs => (certified k).completedInitiate p l f m t hs
    obtain ⟨e_abs, stage, stLt, abs, reachAbs⟩ :=
      installed.settled_absorption_in_completed_component fair.1 hmode linkedJ'
    have reachAbsN : (CompletedJoinGraph W r n).Reachable (W.source e_abs) (W.target core) := by
      have mono := completed_join_graph_mono W (r := r) j'n.le
      have r1 : (CompletedJoinGraph W r n).Reachable (W.source e_abs) (W.source (W.reverse core)) :=
        reachAbs.mono mono
      simpa only [W.source_reverse] using r1
    have abs' : Nonempty (SettledAbsorption W.toLinks r e_abs stage
        (r.stateAt j' (.inl (W.target core))).level installed.core) := by
      have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
      rw [hsrc] at abs
      exact abs
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e_abs, stage, installed.core,
      stLt.trans installed.installedBeforeObservation,
      abs',
      reachTgt.trans reachAbsN.symm⟩)))
  | searching =>
    obtain ⟨a_tgt, aLtJ', instLtA, q, v_tgt, z_tgt, srcQ, sentTgt, _⟩ :=
      installed.searching_epoch_has_prior_report_at_ready_handler fair.1 hmode
        (W.source_reverse core ▸ evJ') (W.source_reverse core ▸ notSearch)
    have srcQ' : W.source q = W.target core := by simpa only [W.source_reverse] using srcQ
    have parAtA : (r.stateAt a_tgt (.inl (W.target core))).parent = some q := by
      have h := (sent_report_has_ready_minimum fair.1 sentTgt).2.2.2.2
      rwa [srcQ'] at h
    have epochFromA : NoInstallation r (W.target core) a_tgt j' := by
      intro k h1 h2
      have h' := installed.epoch k (by omega) h2
      have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
      rwa [hsrc] at h'
    have epochAfterA : NoInstallation r (W.target core) (a_tgt + 1) j' :=
      fun k h1 h2 => epochFromA k (by omega) h2
    have parPres := (metadata_preserved_without_installation fair.1 aLtJ'.le epochFromA).2.2
    have qEq : q = W.reverse core := by
      rw [parEq, parAtA] at parPres
      exact (Option.some.inj parPres).symm
    subst qEq
    have bwTgtEq : (r.stateAt j' (.inl (W.target core))).bestWeight = v_tgt := by
      have h := reported_minimum_eq_of_certified fair.1 certified sentTgt aLtJ'.le
        (by
          have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
          rw [hsrc]
          exact epochAfterA)
      have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
      rwa [hsrc] at h
    have birthLtSent : birth < installed.sentAt := by
      by_contra hle
      have leBirth : installed.sentAt ≤ birth := Nat.le_of_not_gt hle
      have adjSent : (CompletedJoinGraph W r installed.sentAt).Adj
          (W.source (W.reverse (W.reverse core))) (W.target (W.reverse (W.reverse core))) :=
        (certified installed.sentAt).completedInitiate _ _ _ _ _ installed.sent
      rw [W.reverse_reverse] at adjSent
      exact cw.origin.fresh (completed_join_graph_mono W leBirth adjSent)
    have birthLtA : birth < a_tgt :=
      (birthLtSent.trans installed.sendBeforeInstallation).trans instLtA
    have notSearchSrcN : (r.stateAt n (.inl (W.target (W.reverse core)))).phase ≠ .searching := by
      rw [W.target_reverse, allSettled (W.source core) reachSrc]
      decide
    obtain ⟨d'', j'', rx'', u'', tail'', aLtD'', d''LtJ'', j''LtN, evD'', evJ'', headJ'', nonDef''⟩ :=
      quiet_nonsearching_report_serviced fair noRecv deferred notSearchSrcN sentTgt
    rw [W.target_reverse] at evJ'' headJ'' nonDef''
    rw [W.reverse_reverse] at headJ'' nonDef''
    have headJ : (r.stateAt j (.inl (W.source core))).inbox =
        (core, .initiate ((r.stateAt birth (.inl (W.target core))).level + 1)
          (W.weight core) .searching) :: ltail.map (fun x => (x.2.1, x.2.2)) := by
      have h := (inbox_occurrences_erase W.toLinks fair.1 (W.source core) j).symm
      rw [headOccJ, List.map_cons] at h
      exact h
    rcases lt_trichotomy j'' j with j''LtJ | rfl | jLtJ''
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a_tgt, d'', j'', v_tgt, z_tgt, rx'', u'', tail'',
          birthLtA, aLtD'', d''LtJ'', j''LtJ, sentTgt, evD'', evJ'', headJ'', bwTgtEq⟩))))
    · rw [headJ] at headJ''
      cases headJ''
    · have parAtSuccJ : (r.stateAt (j + 1) (.inl (W.source core))).parent = some core := by
        have stEq : r.stateAt (j + 1) = v := by simp only [Path.stateAt, evJ]
        rw [stEq, service_head_effect fair.1.2 evJ headJ]
        exact dispatch_initiate_sets_parent ..
      have steadyToJ'' : NoInstallation r (W.source core) (j + 1) j'' :=
        fun k h1 h2 => steady k h1 (h2.trans j''LtN)
      have parAtJ'' : (r.stateAt j'' (.inl (W.source core))).parent = some core := by
        have pres := (metadata_preserved_without_installation fair.1 (Nat.succ_le_of_lt jLtJ'')
          steadyToJ'').2.2
        rw [pres, parAtSuccJ]
      have notSearchJ'' : (r.stateAt j'' (.inl (W.source core))).phase ≠ .searching := by
        rcases nonDef'' with hnp | hns
        · exact (hnp parAtJ'').elim
        · exact hns
      obtain ⟨srcInst⟩ := latest_parent_has_precise_initiate fair.1 parAtJ''
      have srcInstEqJ : srcInst.installation = j := by
        rcases lt_trichotomy srcInst.installation j with lt | eq | gt
        · exact (srcInst.epoch j (Nat.succ_le_of_lt lt) jLtJ'' v core _ _ _ _ evJ headJ).elim
        · exact eq
        · obtain ⟨t0, l0, f0, m0, tail0, ev0, head0⟩ := srcInst.actual
          exact (steady srcInst.installation (Nat.succ_le_of_lt gt)
            (srcInst.installedBeforeObservation.trans j''LtN)
            t0 core l0 f0 m0 tail0 ev0 head0).elim
      have srcInstSearching : srcInst.mode = .searching := by
        have h := (inbox_occurrences_erase W.toLinks fair.1 (W.source core) srcInst.installation).symm
        rw [srcInst.installedHead, List.map_cons] at h
        rw [srcInstEqJ] at h
        rw [headJ] at h
        exact (Packet.initiate.inj (Prod.mk.inj (List.cons.inj h).1).2).2.2.symm
      obtain ⟨s0, s0LtJ'', jLtS0, q0, w0, z0, srcQ0, sentS0, _⟩ :=
        srcInst.searching_epoch_has_prior_report_at_ready_handler fair.1 srcInstSearching
          evJ'' notSearchJ''
      rw [srcInstEqJ] at jLtS0
      have parAtS0 : (r.stateAt s0 (.inl (W.source core))).parent = some q0 := by
        have h := (sent_report_has_ready_minimum fair.1 sentS0).2.2.2.2
        rwa [srcQ0] at h
      have parS0Eq : (r.stateAt s0 (.inl (W.source core))).parent = some core := by
        have pres := (metadata_preserved_without_installation fair.1 (Nat.succ_le_of_lt jLtS0)
          (fun k h1 h2 => steady k h1 (h2.trans (s0LtJ''.trans j''LtN)))).2.2
        rw [pres, parAtSuccJ]
      have q0Eq : q0 = core := by
        rw [parAtS0] at parS0Eq
        exact Option.some.inj parS0Eq
      rw [q0Eq] at sentS0
      have bwJ''EqW0 : (r.stateAt j'' (.inl (W.source core))).bestWeight = w0 :=
        reported_minimum_eq_of_certified fair.1 certified sentS0 s0LtJ''.le
          (fun k h1 h2 => steady k (by omega) (h2.trans j''LtN))
      have w0EqW : w0 = w := by
        rcases le_total s0 s with le | le
        · have h1 := reported_minimum_eq_of_certified fair.1 certified sentS0 le
            (fun k h1 h2 => steady k (by omega) (h2.trans (sd'.trans (d'j'.trans j'n))))
          have h2 := (sent_report_has_ready_minimum fair.1 sentRep).1
          rw [h1] at h2
          exact h2
        · have h1 := reported_minimum_eq_of_certified fair.1 certified sentRep le
            (fun k h1 h2 => steady k (by omega) (h2.trans (s0LtJ''.trans j''LtN)))
          have h2 := (sent_report_has_ready_minimum fair.1 sentS0).1
          rw [h1] at h2
          exact h2.symm
      have bwJ''EqW : (r.stateAt j'' (.inl (W.source core))).bestWeight = w :=
        bwJ''EqW0.trans w0EqW
      cases imp2 : improves (r.stateAt j'' (.inl (W.source core))).bestWeight v_tgt with
      | true =>
        rcases quiet_post_birth_winning_parent_report_has_strict_rank_join_or_obstruction
            fair onePort cw noSend noRecv live deferred unmarked forest
            reachSrc (birthLtJ.trans jLtJ'') j''LtN evJ'' headJ'' parAtJ'' notSearchJ'' imp2 with
          ⟨r1, e', j''r1, r1n, done1, fresh1, inS1, inT1, unseq⟩ |
          ⟨p', j3, u3, tail3, j''j3, j3n, ev3, head3, bh3, inT3⟩ |
          ⟨x, j3, q3, u3, j''j3, j3n, ev3, bh3, rej3, inX3⟩
        · exact Or.inl ⟨r1, e', jLtJ''.trans_le j''r1, r1n, done1, fresh1, inS1, inT1, unseq⟩
        · exact Or.inr (Or.inl ⟨p', j3, u3, tail3, jLtJ''.trans j''j3, j3n, ev3, head3, bh3, inT3⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨x, j3, q3, u3, jLtJ''.trans_le j''j3, j3n, ev3, bh3, rej3, inX3⟩))
      | false =>
        rw [bwJ''EqW] at imp2
        rw [bwTgtEq] at notWins
        have eqW : w = v_tgt := improves_both_false_eq imp2 notWins
        obtain ⟨wt, hw | hvt⟩ := someFin
        · have hvt' : v_tgt = some wt := eqW.symm.trans hw
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨wt, a_tgt, z_tgt, birthLtA, aLtJ', hvt' ▸ sentTgt, hw, bwTgtEq.trans hvt'⟩))))
        · have hvt' : v_tgt = some wt := bwTgtEq.symm.trans hvt
          have hw' : w = some wt := eqW.trans hvt'
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨wt, a_tgt, z_tgt, birthLtA, aLtJ', hvt' ▸ sentTgt, hw', hvt⟩))))


end DistributedAlgorithms.GHS.Protocol

