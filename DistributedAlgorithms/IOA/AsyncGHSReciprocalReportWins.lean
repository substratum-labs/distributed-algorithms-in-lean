import DistributedAlgorithms.IOA.AsyncGHSReportReopen
import DistributedAlgorithms.IOA.AsyncGHSCoreReportComparison

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Between the physical Report and a later local boundary, changing the
reported minimum without installing requires an actual zero-count debit.
Probe-count accuracy is needed only over this interval. -/
theorem reported_minimum_retained_or_zero_debit
    (run : r.IsExecution (network G)) {a b p v t}
    (sent : r.events.get? a = some (.send p (.report v),t))
    (ordered : a ≤ b) (stable : NoInstallation r (G.source p) (a+1) b)
    (counts : ∀ k, a < k → k < b → ProbeMessageInvariant G (r.stateAt k)) :
    (r.stateAt b (.inl (G.source p))).bestWeight = v ∨
      ∃ k, a < k ∧ k < b ∧
        (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
        Nonempty (ReportDebitOccurrence G r (G.source p) k) := by
  rcases reported_minimum_retained_or_restart run sent ordered counts with unchanged |
    ⟨k,earlier,before,u,e,msg,tail,event,head,restarted,zero,_⟩
  · exact Or.inl unchanged
  · cases msg with
    | initiate l f mode => exact (stable k earlier before u e l f mode tail event head).elim
    | report value =>
      exact Or.inr ⟨k,earlier,before,zero,nonparent_report_has_debit_occurrence run event head restarted⟩
    | connect | test | accept | reject | changeRoot => exact restarted.elim

private theorem reported_minimum_le_comparison_or_zero_debit
    (run : r.IsExecution (network G)) {a n p v t}
    (sent : r.events.get? a = some (.send p (.report v),t))
    (stable : NoInstallation r (G.source p) (min (a+1) n) (max a n))
    (counts : ∀ k, a < k → k < n → ProbeMessageInvariant G (r.stateAt k)) :
    candidateWeight v ≤ candidateWeight (r.stateAt n (.inl (G.source p))).bestWeight ∨
      ∃ k, a < k ∧ k < n ∧
        (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
        Nonempty (ReportDebitOccurrence G r (G.source p) k) := by
  rcases le_or_gt a n with before | after
  · have within : NoInstallation r (G.source p) (a+1) n :=
      fun k start finish => stable k ((min_le_left ..).trans start)
        (finish.trans_le (le_max_right ..))
    rcases reported_minimum_retained_or_zero_debit run sent before within counts with stored | zero
    · exact Or.inl (by rw [stored])
    · exact Or.inr zero
  · have within : NoInstallation r (G.source p) n a :=
      fun k start finish => stable k ((min_le_right ..).trans start)
        (finish.trans_le (le_max_left ..))
    have bound := local_minimum_persists_without_installation run.2 after.le within
    rw [(sent_report_has_ready_minimum run sent).1] at bound
    exact Or.inl bound

/-- If both endpoints favor their local candidate over the value in
the opposite physical Report, an endpoint must have serviced a
zero-count child Report after its own send and before its comparison,
assuming neither local interval contains an installation and the probe
count is accurate. Either comparison may precede its own send. -/
theorem opposite_report_comparisons_require_zero_debit
    (run : r.IsExecution (network G)) {p a b n m left right u v}
    (leftSent : r.events.get? a = some (.send p (.report left),u))
    (rightSent : r.events.get? b = some (.send (G.reverse p) (.report right),v))
    (leftWins : improves (r.stateAt n (.inl (G.source p))).bestWeight right = true)
    (rightWins : improves (r.stateAt m (.inl (G.source (G.reverse p)))).bestWeight left = true)
    (leftStable : NoInstallation r (G.source p) (min (a+1) n) (max a n))
    (rightStable : NoInstallation r (G.source (G.reverse p)) (min (b+1) m) (max b m))
    (leftCounts : ∀ k, a < k → k < n → ProbeMessageInvariant G (r.stateAt k))
    (rightCounts : ∀ k, b < k → k < m → ProbeMessageInvariant G (r.stateAt k)) :
    (∃ k, a < k ∧ k < n ∧ (r.stateAt k (.inl (G.source p))).reportsDue = 0 ∧
      Nonempty (ReportDebitOccurrence G r (G.source p) k)) ∨
    (∃ k, b < k ∧ k < m ∧ (r.stateAt k (.inl (G.source (G.reverse p)))).reportsDue = 0 ∧
      Nonempty (ReportDebitOccurrence G r (G.source (G.reverse p)) k)) := by
  rcases reported_minimum_le_comparison_or_zero_debit run leftSent leftStable leftCounts with
    leftBound | leftZero
  · rcases reported_minimum_le_comparison_or_zero_debit run rightSent rightStable rightCounts with
      rightBound | rightZero
    · have leftStrict := leftBound.trans_lt ((improves_iff_lt ..).mp leftWins)
      have rightStrict := rightBound.trans_lt ((improves_iff_lt ..).mp rightWins)
      exact (lt_asymm leftStrict rightStrict).elim
    · exact Or.inr rightZero
  · exact Or.inl leftZero


end DistributedAlgorithms.GHS.Protocol

