import DistributedAlgorithms.IOA.AsyncGHSSettledQuietCoreBridge
import DistributedAlgorithms.IOA.AsyncGHSReciprocalReportWins

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem wake_preserves_best_hop {ports : List Port} {weight : Port → Nat}
    {s : State Port} (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (wake ports weight s).bestWeight ≠ none → (wake ports weight s).bestHop ≠ none := by
  unfold wake
  split
  · split
    · exact h
    · exact h
  · exact h

omit [DecidableEq Node] [DecidableEq Port] in
private theorem relayReport_preserves_best_hop {s : State Port}
    (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (relayReport s).bestWeight ≠ none → (relayReport s).bestHop ≠ none := by
  unfold relayReport
  split
  · split
    · exact h
    · exact h
  · exact h

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_preserves_best_hop {ports : List Port} {weight : Port → Nat}
    {s : State Port} (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (probe ports weight s).bestWeight ≠ none → (probe ports weight s).bestHop ≠ none := by
  unfold probe
  split
  · exact relayReport_preserves_best_hop h
  · exact h

omit [DecidableEq Node] [DecidableEq Port] in
private theorem updateBest_preserves_best_hop {s : State Port} {p : Port} {w : Option Nat}
    (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (updateBest s p w).bestWeight ≠ none → (updateBest s p w).bestHop ≠ none := by
  unfold updateBest
  split
  · intro _; simp
  · exact h

omit [DecidableEq Node] in
private theorem followBest_preserves_best_hop {s : State Port}
    (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (followBest s).bestWeight ≠ none → (followBest s).bestHop ≠ none := by
  unfold followBest
  cases s.bestHop with
  | none => exact h
  | some p =>
    dsimp only
    split
    · simpa [emit] using h
    · simpa [emit, select] using h

omit [DecidableEq Node] in
private theorem rejectBasic_preserves_best_hop {s : State Port} {p : Port}
    (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (rejectBasic s p).bestWeight ≠ none → (rejectBasic s p).bestHop ≠ none := by
  unfold rejectBasic
  split <;> exact h

omit [DecidableEq Node] in
private theorem dispatch_preserves_best_hop {ports : List Port} {weight : Port → Nat}
    {s : State Port} {p : Port} {m : Packet}
    (h : s.bestWeight ≠ none → s.bestHop ≠ none) :
    (dispatch ports weight s p m).bestWeight ≠ none →
      (dispatch ports weight s p m).bestHop ≠ none := by
  cases m with
  | connect l =>
    dsimp only [dispatch, receiveConnect]
    have hw := wake_preserves_best_hop (ports := ports) (weight := weight) h
    split
    · cases (wake ports weight s).core with
      | none => simpa [select] using hw
      | some f => dsimp only; split <;> simpa [emit, select] using hw
    · split <;> simpa [defer, emit] using hw
  | initiate l f mode =>
    dsimp only [dispatch, receiveInitiate]
    have hreset : ({s with
      level := l
      core := some f
      phase := match mode with | .searching => .searching | .settled => .settled
      parent := some p
      bestHop := none
      bestWeight := none
      reportsDue := s.reportsDue + if mode = .searching then
        (ports.filter fun e => e != p && s.status e == .branch).length else 0
      outbox := s.outbox ++ (ports.filter fun e => e != p && s.status e == .branch).map
        (fun e => (e, .initiate l f mode)) } : State Port).bestWeight ≠ none →
      ({s with
      level := l
      core := some f
      phase := match mode with | .searching => .searching | .settled => .settled
      parent := some p
      bestHop := none
      bestWeight := none
      reportsDue := s.reportsDue + if mode = .searching then
        (ports.filter fun e => e != p && s.status e == .branch).length else 0
      outbox := s.outbox ++ (ports.filter fun e => e != p && s.status e == .branch).map
        (fun e => (e, .initiate l f mode)) } : State Port).bestHop ≠ none := by
      intro hne; exact (hne rfl).elim
    split
    · exact probe_preserves_best_hop hreset
    · exact hreset
  | test l f =>
    dsimp only [dispatch, receiveTest]
    have hw := wake_preserves_best_hop (ports := ports) (weight := weight) h
    split
    · simpa [defer] using hw
    · split
      · simpa [emit] using hw
      · split
        · exact probe_preserves_best_hop (rejectBasic_preserves_best_hop hw)
        · simpa [emit] using rejectBasic_preserves_best_hop (p := p) hw
  | accept =>
    dsimp only [dispatch]
    exact relayReport_preserves_best_hop (updateBest_preserves_best_hop h)
  | reject =>
    dsimp only [dispatch]
    exact probe_preserves_best_hop (rejectBasic_preserves_best_hop h)
  | report w =>
    dsimp only [dispatch, receiveReport]
    split
    · exact relayReport_preserves_best_hop (updateBest_preserves_best_hop h)
    · split
      · simpa [defer] using h
      · split
        · exact followBest_preserves_best_hop h
        · split <;> exact h
  | changeRoot =>
    dsimp only [dispatch]
    exact followBest_preserves_best_hop h

/-- Invariant on `network G`: whenever a node stores a finite `bestWeight`,
it also stores a concrete `bestHop`. -/
theorem bestWeight_some_has_bestHop_invariant (G : Links Node Port) :
    (network G).IsInvariant (fun s => ∀ i, (s (.inl i)).bestWeight ≠ none → (s (.inl i)).bestHop ≠ none) := by
  apply Automaton.isInvariant_of_step
  · intro s init i hne
    have hi : s (.inl i) = initial := init (.inl i)
    rw [hi] at hne
    exact (hne rfl).elim
  · intro s a t _ inv step i
    have part := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]; exact inv i
    · cases a with
      | invoke j u =>
        cases u
        obtain ⟨rfl, ht⟩ := part
        have wakeHop : ∀ s0 : State Port, (s0.bestWeight ≠ none → s0.bestHop ≠ none) →
            (wakeInput G j s0).bestWeight ≠ none → (wakeInput G j s0).bestHop ≠ none := by
          intro s0 h0
          unfold wakeInput
          split
          · exact h0
          · exact wake_preserves_best_hop h0
        rw [ht]
        exact wakeHop _ (inv j)
      | stop j =>
        obtain ⟨rfl, ht⟩ := part
        rw [ht]; exact inv j
      | send e m =>
        obtain ⟨_, _, _, _, ht⟩ := part
        rw [ht]; exact inv i
      | receive e m =>
        obtain ⟨_, ht⟩ := part
        rw [ht]; exact inv i
      | internal j u =>
        cases u
        obtain ⟨rfl, _, _, _, _, ht⟩ := part
        rw [ht]
        unfold handle
        cases (s (.inl j)).inbox with
        | nil => exact inv j
        | cons hd tl => exact dispatch_preserves_best_hop (inv j)
      | respond _ x => exact x.elim

section Fair

variable [Countable Node] [Countable Port]

/-- If a `Report` is physically sent on `p` at `s < n` to a live, quiet
receiver `W.target p` whose phase at `n` is not `.searching` and whose inbox
at `n` contains only deferred messages, then that `Report` is delivered at
`d` (`s < d < n`) and serviced strictly before `n` at some `j` (`d < j < n`)
where `(r.stateAt j (.inl (W.target p))).phase ≠ .searching` (or `parent ≠ some (W.reverse p)`). -/
theorem quiet_nonsearching_report_serviced
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n s p v tx}
    (noRecv : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.receive e m,t))
    (deferred : ∀ x e m, (e,m) ∈ (r.stateAt n (.inl x)).inbox →
      DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) e m)
    (notSearchingN : (r.stateAt n (.inl (W.target p))).phase ≠ .searching)
    (sent : r.events.get? s = some (.send p (.report v), tx)) :
    ∃ d j rx u tail, s < d ∧ d < j ∧ j < n ∧
      r.events.get? d = some (.receive p (.report v), rx) ∧
      r.events.get? j = some (.internal (W.target p) (), u) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, .report v) :: tail ∧
      ((r.stateAt j (.inl (W.target p))).parent ≠ some (W.reverse p) ∨
        (r.stateAt j (.inl (W.target p))).phase ≠ .searching) := by
  obtain ⟨d, sd, rx, received, _⟩ :=
    PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks) r p fair sent
  have dn : d < n := Nat.lt_of_not_ge (fun geN => noRecv d geN p (.report v) rx received)
  have inAtSucc : (W.reverse p, .report v) ∈ (r.stateAt (d + 1) (.inl (W.target p))).inbox := by
    have stEq : r.stateAt (d + 1) = rx := by simp [Path.stateAt, received]
    have part := (fair.1.2 d _ rx received).2 (.inl (W.target p))
    have act : (process W.toLinks (W.target p)).role (.receive p (.report v)) ≠ .absent := by
      simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    have hs : (process W.toLinks (W.target p)).step (r.stateAt d (.inl (W.target p)))
        (.receive p (.report v)) (rx (.inl (W.target p))) := by
      simpa [Participates, PointToPoint.family, endpoints, act] using part
    have hs' : localStep W.toLinks (W.target p) (r.stateAt d (.inl (W.target p)))
        (.receive p (.report v)) (rx (.inl (W.target p))) := hs
    rw [stEq, hs'.2]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have absentN : (W.reverse p, .report v) ∉ (r.stateAt n (.inl (W.target p))).inbox := by
    intro hmem
    have hdef := deferred (W.target p) (W.reverse p) (.report v) hmem
    unfold DeferredAt at hdef
    exact notSearchingN hdef.2
  -- Walk forward from `d + 1` to `n` to find the first step that removes `(W.reverse p, .report v)` from inbox.
  have existsRemoval : ∀ k, d + 1 ≤ k → k ≤ n →
      (W.reverse p, .report v) ∉ (r.stateAt k (.inl (W.target p))).inbox →
      ∃ j, d < j ∧ j < k ∧ ∃ u tail,
        r.events.get? j = some (.internal (W.target p) (), u) ∧
        (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, .report v) :: tail ∧
        ((r.stateAt j (.inl (W.target p))).parent ≠ some (W.reverse p) ∨
          (r.stateAt j (.inl (W.target p))).phase ≠ .searching) := by
    intro k
    induction k with
    | zero => intro hle; omega
    | succ k ih =>
      intro dk kn absSucc
      by_cases inK : (W.reverse p, .report v) ∈ (r.stateAt k (.inl (W.target p))).inbox
      · cases ev : r.events.get? k with
        | none =>
          have stEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, ev]
          exact (absSucc (stEq ▸ inK)).elim
        | some pair =>
          rcases pair with ⟨a, u⟩
          have stEq : r.stateAt (k + 1) = u := by simp [Path.stateAt, ev]
          have hstep := fair.1.2 k a u ev
          have part := hstep.2 (.inl (W.target p))
          unfold Participates at part
          split at part
          · exact (absSucc (stEq ▸ part ▸ inK)).elim
          · cases a with
            | invoke j x =>
              cases x
              obtain ⟨rfl, hu⟩ := part
              have keeps : (W.reverse p, .report v) ∈ (u (.inl (W.target p))).inbox := by
                have wakeKeep : ∀ s0 : State Port, (W.reverse p, .report v) ∈ s0.inbox →
                    (W.reverse p, .report v) ∈ (wakeInput W.toLinks (W.target p) s0).inbox := by
                  intro s0 h0
                  unfold wakeInput
                  split
                  · exact h0
                  · unfold wake; split <;> (try split) <;> exact h0
                rw [hu]
                exact wakeKeep _ inK
              exact (absSucc (stEq ▸ keeps)).elim
            | stop j =>
              obtain ⟨rfl, hu⟩ := part
              exact (absSucc (stEq ▸ hu ▸ inK)).elim
            | send e m =>
              obtain ⟨_, _, _, _, hu⟩ := part
              exact (absSucc (stEq ▸ hu ▸ inK)).elim
            | receive e m =>
              obtain ⟨_, hu⟩ := part
              have keeps : (W.reverse p, .report v) ∈ (u (.inl (W.target p))).inbox := by
                rw [hu]; exact List.mem_append_left _ inK
              exact (absSucc (stEq ▸ keeps)).elim
            | respond _ x => exact x.elim
            | internal j x =>
              cases x
              obtain ⟨rfl, _, _, hne, _, hu⟩ := part
              cases head : (r.stateAt k (.inl (W.target p))).inbox with
              | nil => exact (hne head).elim
              | cons hd tail =>
                rcases hd with ⟨q, m⟩
                have hu' : u (.inl (W.target p)) =
                    dispatch (W.incident (W.target p)) W.weight
                      {r.stateAt k (.inl (W.target p)) with inbox := tail} q m := by
                  rw [hu]; unfold handle; rw [head]
                have memHeadOrTail : (W.reverse p, .report v) = (q, m) ∨ (W.reverse p, .report v) ∈ tail := by
                  rw [head] at inK; exact List.mem_cons.mp inK
                rcases memHeadOrTail with eqPair | inTail
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqPair
                  have dk' : d < k := lt_of_le_of_ne (Nat.le_of_succ_le_succ dk) (fun eq => by
                    have clash := (eq ▸ received).symm.trans ev
                    cases clash)
                  refine ⟨k, dk', Nat.lt_succ_self k, u, tail, ev, head, ?_⟩
                  by_contra both
                  push Not at both
                  obtain ⟨par, srch⟩ := both
                  have defEffect : (u (.inl (W.target p))).inbox = tail ++ [(W.reverse p, .report v)] := by
                    rw [hu']
                    dsimp only [dispatch, receiveReport]
                    rw [ite_eq_right (not_not.mpr par), ite_eq_left srch]
                    rfl
                  exact absSucc (stEq ▸ defEffect ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl))
                · have tailKeeps : ∀ s' : State Port, (W.reverse p, .report v) ∈ s'.inbox →
                      (W.reverse p, .report v) ∈ (dispatch (W.incident (W.target p)) W.weight s' q m).inbox := by
                    intro s' hs'
                    have hprobe : ∀ s0 : State Port, (W.reverse p, .report v) ∈ s0.inbox →
                        (W.reverse p, .report v) ∈ (probe (W.incident (W.target p)) W.weight s0).inbox := by
                      intro s0 h0; unfold probe; split
                      · unfold relayReport; split <;> (try split) <;> simpa [emit] using h0
                      · simpa [emit] using h0
                    have hrej : ∀ s0 : State Port, (W.reverse p, .report v) ∈ s0.inbox →
                        (W.reverse p, .report v) ∈ (rejectBasic s0 q).inbox := by
                      intro s0 h0; unfold rejectBasic; split <;> exact h0
                    have hfollow : ∀ s0 : State Port, (W.reverse p, .report v) ∈ s0.inbox →
                        (W.reverse p, .report v) ∈ (followBest s0).inbox := by
                      intro s0 h0; unfold followBest; cases s0.bestHop with
                      | none => exact h0
                      | some _ => dsimp only; split <;> simpa [emit, select] using h0
                    cases m with
                    | connect l =>
                      dsimp only [dispatch, receiveConnect]
                      have hw : (W.reverse p, .report v) ∈ (wake (W.incident (W.target p)) W.weight s').inbox := by
                        unfold wake; split <;> (try split) <;> exact hs'
                      split
                      · cases (wake (W.incident (W.target p)) W.weight s').core with
                        | none => simpa [select] using hw
                        | some f => dsimp only; split <;> simpa [emit, select] using hw
                      · split
                        · exact List.mem_append_left _ hw
                        · simpa [emit] using hw
                    | initiate l f mode =>
                      dsimp only [dispatch, receiveInitiate]
                      split
                      · exact hprobe _ hs'
                      · exact hs'
                    | test l f =>
                      dsimp only [dispatch, receiveTest]
                      have hw : (W.reverse p, .report v) ∈ (wake (W.incident (W.target p)) W.weight s').inbox := by
                        unfold wake; split <;> (try split) <;> exact hs'
                      split
                      · exact List.mem_append_left _ hw
                      · split
                        · simpa [emit] using hw
                        · split
                          · exact hprobe _ (hrej _ hw)
                          · simpa [emit] using hrej _ hw
                    | accept =>
                      dsimp only [dispatch]; unfold relayReport updateBest
                      split <;> (try split) <;> (try split) <;> simpa [emit] using hs'
                    | reject =>
                      dsimp only [dispatch]
                      exact hprobe _ (hrej _ hs')
                    | report w =>
                      dsimp only [dispatch, receiveReport]
                      split
                      · unfold relayReport updateBest; split <;> (try split) <;> (try split) <;> simpa [emit] using hs'
                      · split
                        · exact List.mem_append_left _ hs'
                        · split
                          · exact hfollow _ hs'
                          · split <;> exact hs'
                    | changeRoot =>
                      dsimp only [dispatch]
                      exact hfollow _ hs'
                  exact (absSucc (stEq ▸ hu' ▸ tailKeeps _ inTail)).elim
      · have dk' : d + 1 ≤ k := by
          by_cases eq : d + 1 = k + 1
          · exfalso
            have : k = d := Nat.succ.inj eq.symm
            subst this
            exact absSucc inAtSucc
          · omega
        obtain ⟨j, dj, jk, rest⟩ := ih dk' (Nat.le_of_succ_le kn) inK
        exact ⟨j, dj, Nat.lt_succ_of_lt jk, rest⟩
  obtain ⟨j, dj, jn, u, tail, ev, head, nonDef⟩ := existsRemoval n dn le_rfl absentN
  exact ⟨d, j, rx, u, tail, sd, dj, jn, received, ev, head, nonDef⟩

/-- When a node `i` executes a non-deferring parent `Report` service at `j < n`
in a quiet, live execution (`noSend`, `live`):
- if `improves bestWeight v = true`, then `i` physically sends `.changeRoot`
  or `.connect` strictly before `n` (`WinningParentReportAt r i j`);
- if `v = none ∧ bestWeight = none`, then `(r.stateAt (j + 1) (.inl i)).phase = .halted`. -/
theorem parent_report_service_halts_or_sends_followBest
    (fair : r.IsFairExecution (tasks W.toLinks))
    {n j i p v u tail}
    (noSend : ∀ k ≥ n, ∀ e m t, r.events.get? k ≠ some (.send e m, t))
    (live : ∀ k x, (r.stateAt k (.inl x)).stopped = false)
    (ev : r.events.get? j = some (.internal i (), u))
    (head : (r.stateAt j (.inl i)).inbox = (p, .report v) :: tail)
    (par : (r.stateAt j (.inl i)).parent = some p)
    (notSearch : (r.stateAt j (.inl i)).phase ≠ .searching) :
    (improves (r.stateAt j (.inl i)).bestWeight v = true →
      WinningParentReportAt r i j ∧
        ∃ s < n, j < s ∧ ∃ e z,
          r.events.get? s = some (.send e .changeRoot, z) ∨
          ∃ l, r.events.get? s = some (.send e (.connect l), z)) ∧
    (v = none ∧ (r.stateAt j (.inl i)).bestWeight = none →
      (r.stateAt (j + 1) (.inl i)).phase = .halted) := by
  have stEq : r.stateAt (j + 1) = u := by simp [Path.stateAt, ev]
  have eff := service_head_effect fair.1.2 ev head
  refine ⟨fun wins => ?_, fun ⟨hv, hbw⟩ => ?_⟩
  · have winAt : WinningParentReportAt r i j := ⟨p, v, u, tail, ev, head, par, notSearch, wins⟩
    have bwNe : (r.stateAt j (.inl i)).bestWeight ≠ none := by
      intro hnone; rw [hnone] at wins; cases v <;> simp [improves] at wins
    have hopNe : (r.stateAt j (.inl i)).bestHop ≠ none :=
      bestWeight_some_has_bestHop_invariant W.toLinks |>.stateAt fair.1 j i bwNe
    cases hhop : (r.stateAt j (.inl i)).bestHop with
    | none => exact (hopNe hhop).elim
    | some e =>
      have effFollow : u (.inl i) = followBest {r.stateAt j (.inl i) with inbox := tail} := by
        rw [eff]
        unfold dispatch receiveReport
        simp only [par, ne_eq, not_true_eq_false, ↓reduceIte, notSearch, wins]
        rfl
      have staged : (e, .changeRoot) ∈ (r.stateAt (j + 1) (.inl i)).outbox ∨
          (e, .connect (r.stateAt j (.inl i)).level) ∈ (r.stateAt (j + 1) (.inl i)).outbox := by
        rw [stEq, effFollow]
        unfold followBest
        dsimp only
        rw [hhop]
        dsimp only
        by_cases isBr : (r.stateAt j (.inl i)).status e = .branch
        · left
          rw [ite_eq_left isBr]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        · right
          rw [ite_eq_right isBr]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      obtain ⟨finish, drains⟩ := fair_live_outbox_flush fair (i := i) (first := j + 1)
        (fun h _ => live h i)
      rcases staged with chg | conn
      · obtain ⟨s, sAfter, z, sent, _⟩ := drains.member_sent_and_received chg
        have sn : s < n := Nat.lt_of_not_ge (fun geN => noSend s geN e .changeRoot z sent)
        exact ⟨winAt, s, sn, sAfter, e, z, Or.inl sent⟩
      · obtain ⟨s, sAfter, z, sent, _⟩ := drains.member_sent_and_received conn
        have sn : s < n := Nat.lt_of_not_ge (fun geN => noSend s geN e (.connect _) z sent)
        exact ⟨winAt, s, sn, sAfter, e, z, Or.inr ⟨_, sent⟩⟩
  · rw [stEq, eff]
    unfold dispatch receiveReport
    simp [par, notSearch, hv, hbw, improves]

end Fair


end DistributedAlgorithms.GHS.Protocol

