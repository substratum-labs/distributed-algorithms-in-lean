import DistributedAlgorithms.IOA.AsyncABDSWMREndToEnd
import DistributedAlgorithms.IOA.FairExtension
import DistributedAlgorithms.SharedMemory.AtomicHistorySafety

/-! A finite prefix of the single-writer ABD register can include stopped ports.
For history safety, replay the prefix with these ports still alive. A port
that has already stopped can receive FIFO deliveries in this replay, but it
cannot be the source of an original invocation, response or send. -/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

variable {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}

private def ReplayAgreement (s t : ABDConfig n Val) : Prop :=
  (∀ i, (node t i).stopped = false) ∧
  (∀ i, (node s i).stopped = false → node s i = node t i) ∧
  (∀ e, wire s e = wire t e)

private def AcceptedInvoke (s : ABDConfig n Val) (a : ABDAct n Val) : Prop :=
  match a with
  | .invoke i inp => (node s i).phase = .idle ∧ (node s i).stopped = false ∧
      (∀ v, inp = .write v → i = writer)
  | _ => True

private def EventHistory (s : ABDConfig n Val) (a : ABDAct n Val) : List (HistEvent Val) :=
  match a with
  | .invoke i inp => [.invoke ⟨i.val, (node s i).opSeq⟩ inp]
  | .respond i out => [.respond ⟨i.val, (node s i).opSeq⟩ out]
  | _ => []

private theorem node_nonstop_preserves_flag
    {i : Fin n} {a : ABDAct n Val} {s t : NodeState n Val}
    (step : (nodeAutomaton v0 writer i).step s a t) (noStop : ∀ j, a ≠ .stop j) :
    t.stopped = s.stopped := by
  cases a with
  | stop j => exact (noStop j rfl).elim
  | internal _ e => exact e.elim
  | invoke j inp =>
      simp only [nodeAutomaton] at step
      obtain ⟨_, update⟩ := step
      cases hs : s.stopped <;> cases hp : s.phase <;> cases inp <;>
        simp only [hs, hp] at update
      all_goals try split at update
      all_goals first | exact congrArg NodeState.stopped update | rw [update]; exact hs
  | respond j out =>
      obtain ⟨_, _, _, _, rfl⟩ := step
      rfl
  | send e msg =>
      obtain ⟨_, _, update⟩ := step
      cases msg with
      | query => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := update; rfl
      | writeMsg =>
          rcases update with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
      | queryResp | writeAck => obtain ⟨_, _, rfl⟩ := update; rfl
  | receive e msg =>
      simp only [nodeAutomaton] at step
      obtain ⟨_, update⟩ := step
      cases hs : s.stopped with
      | true =>
          simp only [hs, ↓reduceIte] at update
          rw [update]; exact hs
      | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at update
          cases msg with
          | query | writeMsg => rw [update]
          | queryResp | writeAck =>
              rename_i opId
              cases hp : s.phase <;> simp only [hp] at update
              all_goals try split_ifs at update
              all_goals rw [update]; try exact hs

private theorem step_node_live {a : ABDAct n Val} {s t : ABDConfig n Val}
    (step : (network v0 writer).step s a t) (valid : AcceptedInvoke (writer := writer) s a)
    {i : Fin n}
    (participant : PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent)
    (notReceive : ∀ e m, a ≠ .receive e m) (notStop : ∀ j, a ≠ .stop j) :
    (node s i).stopped = false := by
  have localStep := step.2 (.inl i)
  simp only [Participates, family, endpoints, nodeAutomaton, participant, ↓reduceIte] at localStep
  cases a with
  | send => exact localStep.2.1
  | respond => exact localStep.2.1
  | internal _ e => exact e.elim
  | receive e m => exact (notReceive e m rfl).elim
  | stop j => exact (notStop j rfl).elim
  | invoke j inp =>
      obtain rfl := localStep.1
      exact valid.2.1

private theorem replay_stop {s s' t : ABDConfig n Val} {j : Fin n}
    (step : (network v0 writer).step s (.stop j) s')
    (agree : ReplayAgreement s t) :
    ReplayAgreement s' t := by
  refine ⟨agree.1, ?_, ?_⟩
  · intro i live
    have part := step.2 (.inl i)
    by_cases same : j = i
    · subst j
      have change : node s' i = { node s i with stopped := true } := by
        simpa [Participates, family, endpoints, nodeAutomaton, PointToPoint.role,
          PointToPoint.control, listener] using part
      simp [change] at live
    · have unchanged : node s' i = node s i := by
        simpa [Participates, family, endpoints, nodeAutomaton, PointToPoint.role,
          PointToPoint.control, listener, same, LocalState] using part
      rw [unchanged] at live ⊢
      exact agree.2.1 i live
  · intro e
    have part := step.2 (.inr e)
    have unchanged : wire s' e = wire s e := by
      simpa [Participates, family, fifo, LabeledFIFO.channel, port, LocalState] using part
    exact unchanged.trans (agree.2.2 e)

private theorem replay_nonstop {s s' t : ABDConfig n Val} {a : ABDAct n Val}
    (step : (network v0 writer).step s a s') (agree : ReplayAgreement s t)
    (valid : AcceptedInvoke (writer := writer) s a) (noStop : ∀ j, a ≠ .stop j) :
    ∃ t', (network v0 writer).step t a t' ∧ ReplayAgreement s' t' := by
  classical
  have nodeNext (i : Fin n) :
      ∃ u : NodeState n Val,
        Participates (nodeAutomaton v0 writer i) (node t i) a u ∧
        u.stopped = false ∧ ((node s' i).stopped = false → node s' i = u) := by
    have h := step.2 (.inl i)
    by_cases present : PointToPoint.role (completeTopo n) (.inl i) a = .absent
    · have unchanged : node s' i = node s i := by
        simpa only [Participates, family, endpoints, nodeAutomaton, present, ↓reduceIte, LocalState] using h
      refine ⟨node t i, ?_, agree.1 i, ?_⟩
      · simp [Participates, nodeAutomaton, present]
      · rw [unchanged]
        exact agree.2.1 i
    · have sourceStep : (nodeAutomaton v0 writer i).step (node s i) a (node s' i) := by
        simpa only [Participates, family, endpoints, nodeAutomaton, present, ↓reduceIte, LocalState] using h
      have flag := node_nonstop_preserves_flag sourceStep noStop
      by_cases live : (node s i).stopped = false
      · refine ⟨node s' i, ?_, flag.trans live, fun _ => rfl⟩
        simpa only [Participates, nodeAutomaton, present, ↓reduceIte,
          ← agree.2.1 i live] using sourceStep
      · have receive : ∃ e m, a = .receive e m := by
          by_contra missing
          exact live (step_node_live step valid present
            (fun e m eq => missing ⟨e, m, eq⟩) noStop)
        obtain ⟨e, m, rfl⟩ := receive
        have input : (nodeAutomaton v0 writer i).role (.receive e m) = .input := by
          simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener,
            completeTopo] at present ⊢
          exact present
        obtain ⟨u, localStep⟩ := (nodeAutomaton v0 writer i).input_enabled _ _ input
        refine ⟨u, ?_, (node_nonstop_preserves_flag localStep noStop).trans (agree.1 i),
          fun live' => (live (flag.symm.trans live')).elim⟩
        simpa [Participates, nodeAutomaton, present] using localStep
  let t' : ABDConfig n Val
    | .inl i => Classical.choose (nodeNext i)
    | .inr e => wire s' e
  refine ⟨t', ⟨step.1, ?_⟩, ?_⟩
  · intro c
    cases c with
    | inl i => exact (Classical.choose_spec (nodeNext i)).1
    | inr e =>
      have h := step.2 (.inr e)
      change Participates (fifo e) (wire t e) a (wire s' e)
      rw [← agree.2.2 e]
      exact h
  · exact ⟨fun i => (Classical.choose_spec (nodeNext i)).2.1,
      fun i => (Classical.choose_spec (nodeNext i)).2.2, fun _ => rfl⟩

private theorem replay_eventHistory {s s' t : ABDConfig n Val} {a : ABDAct n Val}
    (step : (network v0 writer).step s a s') (agree : ReplayAgreement s t)
    (valid : AcceptedInvoke (writer := writer) s a) :
    EventHistory s a = EventHistory t a := by
  cases a with
  | invoke i inp =>
      simp only [EventHistory, agree.2.1 i valid.2.1]
  | respond i out =>
      have live := step_node_live step valid (i := i)
        (by simp [PointToPoint.role, PointToPoint.control])
        (by simp) (by simp)
      simp only [EventHistory, agree.2.1 i live]
  | stop | internal | send | receive => rfl

private theorem history_prefix_eq {p q : Path (ABDConfig n Val) (ABDAct n Val)}
    (initial : p.start = q.start) {k : Nat}
    (events : ∀ j < k, p.events.get? j = q.events.get? j) :
    prefixHistory p k = prefixHistory q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have prev j (lt : j < k) := events j (Nat.lt_succ_of_lt lt)
      simp only [prefixHistory, ih prev, historyAt, events k (Nat.lt_succ_self k),
        Path.stateAt_eq_of_prefix initial k prev]

private theorem append_legal_step {s : ABDConfig n Val}
    {xs : List (ABDAct n Val × ABDConfig n Val)} {a : ABDAct n Val} {t : ABDConfig n Val}
    (run : (Path.ofList s xs).IsExecution (network v0 writer))
    (step : (network v0 writer).step ((Path.ofList s xs).stateAt xs.length) a t) :
    (Path.ofList s (xs ++ [(a, t)])).IsExecution (network v0 writer) := by
  have same j (before : j < xs.length) :
      (Path.ofList s (xs ++ [(a, t)])).events.get? j =
        (Path.ofList s xs).events.get? j := List.getElem?_append_left before
  refine ⟨run.1, ?_⟩
  intro k act st hit
  have bounded : k < (xs ++ [(a, t)]).length :=
    (List.getElem?_eq_some_iff.mp hit).1
  by_cases before : k < xs.length
  · rw [Path.stateAt_eq_of_prefix (r := Path.ofList s (xs ++ [(a, t)]))
      (q := Path.ofList s xs) rfl k
      (fun j hj => same j (hj.trans before))]
    exact run.2 k act st ((same k before).symm.trans hit)
  · simp only [List.length_append, List.length_singleton] at bounded
    have atEnd : k = xs.length := by omega
    subst k
    have last : (a, t) = (act, st) := by
      apply Option.some.inj
      have last : (xs ++ [(a, t)])[xs.length]? = some (a, t) := by simp
      exact last.symm.trans hit
    cases last
    rw [Path.stateAt_eq_of_prefix (r := Path.ofList s (xs ++ [(a, t)]))
      (q := Path.ofList s xs) rfl xs.length same]
    exact step

/-- Stops can be omitted from a finite well-formed SWMR ABD prefix without
changing its invocation/reply history. FIFO deliveries stay in order even
if their destination had stopped in the original execution. This replay
claims equality of the register history, with stop events omitted. -/
theorem abd_swmr_stop_free_history
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (run : r.IsExecution (network v0 writer)) (client : SWMRWellFormedClient writer r)
    (k : Nat) :
    ∃ xs : List (ABDAct n Val × ABDConfig n Val),
      let p := Path.ofList r.start xs
      p.IsExecution (network v0 writer) ∧
      SWMRWellFormedClient writer p ∧
      (∀ j i t, p.events.get? j ≠ some (.stop i, t)) ∧
      prefixHistory p xs.length = prefixHistory r k := by
  let P k := ∃ xs : List (ABDAct n Val × ABDConfig n Val),
    let p := Path.ofList r.start xs
    p.IsExecution (network v0 writer) ∧ SWMRWellFormedClient writer p ∧
    (∀ j i t, p.events.get? j ≠ some (.stop i, t)) ∧
    prefixHistory p xs.length = prefixHistory r k ∧
    ReplayAgreement (r.stateAt k) (p.stateAt xs.length)
  suffices result : P k by
    obtain ⟨xs, valid, wf, stops, hist, _⟩ := result
    exact ⟨xs, valid, wf, stops, hist⟩
  induction k with
  | zero =>
      refine ⟨[], ⟨run.1, ?_⟩, ?_, ?_, rfl, ?_⟩
      · intro j a t hit; cases j <;> cases hit
      · intro j i inp t hit; cases j <;> cases hit
      · intro j i t hit; cases j <;> cases hit
      · refine ⟨?_, fun _ _ => rfl, fun _ => rfl⟩
        intro i
        have init := run.1 (.inl i)
        change node r.start i = initState v0 at init
        change (node r.start i).stopped = false
        rw [init]
        rfl
  | succ k ih =>
      obtain ⟨xs, valid, wf, stops, hist, agree⟩ := ih
      let p := Path.ofList r.start xs
      cases hit : r.events.get? k with
      | none =>
          refine ⟨xs, valid, wf, stops, ?_, ?_⟩
          · simp [prefixHistory, historyAt, hit, hist]
          · simpa only [Path.stateAt, hit] using agree
      | some pair =>
          obtain ⟨a, s'⟩ := pair
          have step := run.2 k a s' hit
          have state : r.stateAt (k + 1) = s' := by simp [Path.stateAt, hit]
          by_cases isStop : ∃ i, a = .stop i
          · obtain ⟨i, rfl⟩ := isStop
            refine ⟨xs, valid, wf, stops, ?_, ?_⟩
            · simp [prefixHistory, historyAt, hit, hist]
            · rw [state]
              exact replay_stop step agree
          · have accepted : AcceptedInvoke (writer := writer) (r.stateAt k) a := by
              cases a with
              | invoke i inp => exact client k i inp s' hit
              | stop | send | receive | internal | respond => trivial
            obtain ⟨t', lifted, relation⟩ :=
              replay_nonstop step agree accepted (fun j h => isStop ⟨j, h⟩)
            let q := Path.ofList r.start (xs ++ [(a, t')])
            have same j (before : j < xs.length) : q.events.get? j = p.events.get? j :=
              List.getElem?_append_left before
            have last : q.events.get? xs.length = some (a, t') :=
              by change (xs ++ [(a, t')])[xs.length]? = _; simp
            have atLast : q.stateAt xs.length = p.stateAt xs.length := Path.stateAt_eq_of_prefix (r := q) (q := p) rfl xs.length same
            have atEnd : q.stateAt (xs ++ [(a, t')]).length = t' := by
              simp [q, Path.stateAt, last]
            have eqLast {j : Nat} {e : ABDAct n Val} {t : ABDConfig n Val}
                (caught : q.events.get? j = some (e, t)) (bound : xs.length ≤ j) :
                j = xs.length ∧ a = e := by
              have within : j < (xs ++ [(a, t')]).length :=
                (List.getElem?_eq_some_iff.mp caught).1
              have eq : j = xs.length := by simp at within; omega
              subst j
              exact ⟨rfl, congrArg Prod.fst (Option.some.inj (last.symm.trans caught))⟩
            refine ⟨xs ++ [(a, t')], append_legal_step valid lifted, ?_, ?_, ?_, ?_⟩
            · intro j i inp t caught
              by_cases before : j < xs.length
              · rw [Path.stateAt_eq_of_prefix (r := q) (q := p) rfl j fun l hl => same l (hl.trans before)]
                exact wf j i inp t ((same j before).symm.trans caught)
              · obtain ⟨rfl, eq⟩ := eqLast caught (Nat.le_of_not_gt before)
                subst a
                rw [atLast, ← agree.2.1 i accepted.2.1]
                exact accepted
            · intro j i t caught
              by_cases before : j < xs.length
              · exact stops j i t ((same j before).symm.trans caught)
              · exact isStop ⟨i, (eqLast caught (Nat.le_of_not_gt before)).2⟩
            · have observed := replay_eventHistory step agree accepted
              change prefixHistory q ((xs ++ [(a, t')]).length) = _
              simp only [List.length_append, List.length_singleton, prefixHistory]
              rw [history_prefix_eq (p := q) (q := p) rfl same, hist]
              congr 1
              cases a <;> simp [historyAt, last, hit, atLast, EventHistory] at observed ⊢
              all_goals exact observed.symm
            · change ReplayAgreement (r.stateAt (k + 1))
                (q.stateAt (xs ++ [(a, t')]).length)
              rw [atEnd, state]
              exact relation

private theorem invoke_active {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (run : r.IsExecution (network v0 writer)) (client : SWMRWellFormedClient writer r)
    {k i inp s'} (hit : r.events.get? k = some (.invoke i inp, s')) :
    (node (r.stateAt (k + 1)) i).phase ≠ .idle := by
  obtain ⟨idle, live, writePort⟩ := client k i inp s' hit
  rcases node_step_of_exec run hit i with ⟨absent, _⟩ | ⟨_, step⟩
  · simp [PointToPoint.role, PointToPoint.control, listener] at absent
  · obtain ⟨_, update⟩ := step
    simp only [Path.stateAt, hit]
    cases inp with
    | read => simp only [idle, live] at update; rw [update]; intro h; cases h
    | write value =>
        have own := writePort value rfl
        subst i
        simp only [idle, live, ↓reduceIte] at update
        rw [update]
        intro h
        cases h

theorem seq_preserved_until_reply {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (run : r.IsExecution (network v0 writer)) (i : Fin n) {first last : Nat}
    (bounds : first ≤ last)
    (quiet : ∀ j, first ≤ j → j < last → ∀ out cfg, r.events.get? j ≠ some (.respond i out, cfg)) :
    (node (r.stateAt last) i).opSeq = (node (r.stateAt first) i).opSeq := by
  induction bounds with
  | refl => rfl
  | @step j prev ih =>
      have eq := ih fun k lo hi => quiet k lo (Nat.lt_succ_of_lt hi)
      rcases opSeq_step run j i with same | ⟨out, cfg, _, reply, _⟩
      · exact same.trans eq
      · exact (quiet j prev (Nat.lt_succ_self j) out cfg reply).elim

/-- Every invocation at a surviving port has a later response with its own
operation identifier. The first response after the invocation witnesses
the claim, under the majority and network fairness hypotheses. -/
theorem abd_swmr_invocation_eventually_matched
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer)) (client : SWMRWellFormedClient writer r)
    {alive : Finset (Fin n)} (majority : n < 2 * alive.card) (survive : AliveSet r alive)
    {k i inp s'} (live : i ∈ alive) (invoke : r.events.get? k = some (.invoke i inp, s')) :
    ∃ j > k, ∃ out cfg, r.events.get? j = some (.respond i out, cfg) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt k) i).opSeq := by
  have eventually := abd_swmr_eventually_responds fair majority survive live
    (invoke_active fair.1 client invoke)
  let replyAt j := k + 1 ≤ j ∧ ∃ out cfg, r.events.get? j = some (.respond i out, cfg)
  have existsReply : ∃ j, replyAt j := eventually
  classical
  let j := Nat.find existsReply
  obtain ⟨later, out, cfg, hit⟩ := Nat.find_spec existsReply
  refine ⟨j, later, out, cfg, hit, seq_preserved_until_reply fair.1 i (Nat.le_of_lt later) ?_⟩
  intro m _ before out' cfg' response
  have strictlyLater : k + 1 ≤ m := by
    by_contra! notLater
    have eq : m = k := by omega
    subst m
    rw [invoke] at response
    cases response
  exact (Nat.find_min existsReply before) ⟨strictlyLater, out', cfg', response⟩

private theorem exists_idx_of_respond
    (r : Path (ABDConfig n Val) (ABDAct n Val)) {N k : Nat} (lt : k < N)
    {i : Fin n} {out : RegOutput Val} {t : ABDConfig n Val}
    (hit : r.events.get? k = some (.respond i out, t)) :
    ∃ idx : Fin (prefixHistory r N).length,
      stepOfIdx r N idx = k ∧
      (prefixHistory r N).get idx = .respond ⟨i.val, (node (r.stateAt k) i).opSeq⟩ out := by
  induction N with
  | zero => omega
  | succ m ih =>
      by_cases before : k < m
      · obtain ⟨idx, time, event⟩ := ih before
        have within : idx.val < (prefixHistory r (m + 1)).length := by
          simp only [prefixHistory, List.length_append]; omega
        refine ⟨⟨idx.val, within⟩, ?_, ?_⟩
        · simp only [stepOfIdx, histSteps, List.get_eq_getElem]
          rw [List.getElem_append_left (by rw [histSteps_length]; exact idx.isLt)]
          exact time
        · simp only [prefixHistory, List.get_eq_getElem]
          rw [List.getElem_append_left idx.isLt]
          exact event
      · have eq : k = m := by omega
        subst m
        have length : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
          simp [prefixHistory, historyAt, hit]
        let idx : Fin (prefixHistory r (k + 1)).length := ⟨(prefixHistory r k).length, by omega⟩
        refine ⟨idx, ?_, ?_⟩
        · simp only [stepOfIdx, histSteps, idx, List.get_eq_getElem]
          rw [List.getElem_append_right (by rw [histSteps_length]; exact le_rfl)]
          simp [hit, histSteps_length]
        · simp only [List.get_eq_getElem, prefixHistory, historyAt, idx]
          rw [List.getElem_append_right le_rfl]
          simp [hit]

private theorem stepOfIdx_lt_iff (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat)
    {i j : Fin (prefixHistory r N).length} :
    stepOfIdx r N i < stepOfIdx r N j ↔ i < j := by
  constructor
  · intro lt
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · exact (Nat.lt_irrefl _ lt).elim
    · exact (Nat.lt_asymm lt (stepOfIdx_strictMono r N h)).elim
  · exact stepOfIdx_strictMono r N

private theorem matching_invoke_of_respond
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    {k i out cfg} (hit : r.events.get? k = some (.respond i out, cfg)) :
    ∃ j < k, ∃ inp t, r.events.get? j = some (.invoke i inp, t) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt k) i).opSeq := by
  rcases node_step_of_exec run hit i with ⟨absent, _⟩ | ⟨_, step⟩
  · simp [PointToPoint.role, PointToPoint.control] at absent
  · obtain ⟨_, _, tag, ready, _⟩ := step
    have phase := (abd_swmr_op_invariant run k).phaseOk i
    rw [ready] at phase
    cases out with
    | ack =>
        obtain ⟨rfl, j, before, v, ⟨t, call, _⟩, seq⟩ := phase.2.1 rfl
        exact ⟨j, before, .write v, t, call, seq⟩
    | value v =>
        obtain ⟨Q, quorum, query⟩ := phase.2.2 v rfl
        have nonempty : Q.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.mp h] at quorum
          simp at quorum
        obtain ⟨p, member⟩ := nonempty
        obtain ⟨j, t, before, noLater, ⟨⟨x, call⟩, seq⟩, _⟩ := query p member
        have strict : j < k := by
          apply Nat.lt_of_le_of_ne (before.trans noLater)
          intro eq
          subst j
          rw [hit] at call
          cases call
        exact ⟨j, strict, .read, x, call, seq⟩

private theorem first_reply_between_invokes
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer r)
    {first last i a b x y} (before : first < last)
    (call₁ : r.events.get? first = some (.invoke i a, x))
    (call₂ : r.events.get? last = some (.invoke i b, y)) :
    ∃ j, first < j ∧ j < last ∧ ∃ out t, r.events.get? j = some (.respond i out, t) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt first) i).opSeq := by
  classical
  let replyAt j := first < j ∧ j < last ∧ ∃ out t, r.events.get? j = some (.respond i out, t)
  have existsReply : ∃ j, replyAt j := by
    by_contra noReply
    have same := seq_preserved_until_reply run i (Nat.le_of_lt before) (last := last)
      (first := first) (fun j lower upper out t hit => by
        by_cases eq : j = first
        · subst j
          rw [call₁] at hit
          cases hit
        · exact noReply ⟨j, Nat.lt_of_le_of_ne lower (Ne.symm eq), upper, out, t, hit⟩)
    exact (Nat.ne_of_lt before) (invoke_opSeq_unique run client call₁ call₂ same.symm)
  let j := Nat.find existsReply
  obtain ⟨lower, upper, out, t, hit⟩ := Nat.find_spec existsReply
  refine ⟨j, lower, upper, out, t, hit,
    seq_preserved_until_reply run i (Nat.le_of_lt lower) ?_⟩
  intro l le lt out' t' earlier
  by_cases eq : l = first
  · subst l
    rw [call₁] at earlier
    cases earlier
  · exact Nat.find_min existsReply lt
      ⟨Nat.lt_of_le_of_ne le (Ne.symm eq), lt.trans upper, out', t', earlier⟩

/-- The operation identifiers in an executable, well-formed ABD client
history uniquely match responses to calls and enforce sequential use at
each port. -/
theorem abd_swmr_prefix_wellFormed
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer r) (N : Nat) :
    WellFormed (prefixHistory r N) := by
  let h := prefixHistory r N
  have inv {i : Fin h.length} {key inp} (event : h.get i = .invoke key inp) :=
    (histEvent_at_stepOfIdx r N i).1 key inp event
  have resp {i : Fin h.length} {key out} (event : h.get i = .respond key out) :=
    (histEvent_at_stepOfIdx r N i).2 key out event
  have strict : StrictMono (stepOfIdx r N) := fun _ _ lt => stepOfIdx_strictMono r N lt
  have inj := strict.injective
  refine ⟨?_, ?_, ?_⟩
  · intro i j same kind
    change (h.get i).key = (h.get j).key at same
    change (h.get i).isInvocation = (h.get j).isInvocation at kind
    cases ei : h.get i with
    | invoke ki a =>
        cases ej : h.get j with
        | respond kj b => rw [ei, ej] at kind; cases kind
        | invoke kj b =>
            simp only [ei, ej, Event.key] at same
            subst kj
            obtain ⟨p, x, hp, idp, call₁⟩ := inv ei
            obtain ⟨q, y, hq, idq, call₂⟩ := inv ej
            have eq : q = p := Fin.ext (hq.trans hp.symm)
            subst q
            exact inj (invoke_opSeq_unique run client call₁ call₂ (idp.trans idq.symm))
    | respond ki a =>
        cases ej : h.get j with
        | invoke kj b => rw [ei, ej] at kind; cases kind
        | respond kj b =>
            simp only [ei, ej, Event.key] at same
            subst kj
            obtain ⟨p, x, hp, idp, reply₁⟩ := resp ei
            obtain ⟨q, y, hq, idq, reply₂⟩ := resp ej
            have eq : q = p := Fin.ext (hq.trans hp.symm)
            subst q
            exact inj (respond_opSeq_unique run reply₁ reply₂ (idp.trans idq.symm))
  · intro j kind
    change (h.get j).isInvocation = false at kind
    cases ej : h.get j with
    | invoke => rw [ej] at kind; cases kind
    | respond key out =>
        obtain ⟨p, cfg, process, sequence, reply⟩ := resp ej
        obtain ⟨k, before, inp, t, call, seq⟩ := matching_invoke_of_respond run reply
        obtain ⟨i, index, ei⟩ := exists_idx_of_invoke r (before.trans (stepOfIdx_lt r N j)) call
        have equalKey : (⟨p.val, (node (r.stateAt k) p).opSeq⟩ : Key) = key := by
          cases key
          simp_all
        refine ⟨i, (stepOfIdx_lt_iff r N).mp (index ▸ ?_), ?_, ?_⟩
        · exact before
        · rw [ei, equalKey]; rfl
        · rw [ei]; rfl
  · rintro i j ⟨order, kind₁, kind₂, process⟩
    change (h.get i).isInvocation = true at kind₁
    change (h.get j).isInvocation = true at kind₂
    change (h.get i).key.process = (h.get j).key.process at process
    cases ei : h.get i with
    | respond => rw [ei] at kind₁; cases kind₁
    | invoke key₁ a =>
        cases ej : h.get j with
        | respond => rw [ej] at kind₂; cases kind₂
        | invoke key₂ b =>
            simp only [ei, ej, Event.key] at process
            obtain ⟨p, x, hp, idp, call₁⟩ := inv ei
            obtain ⟨q, y, hq, _, call₂⟩ := inv ej
            have eq : q = p := Fin.ext (hq.trans (process.symm.trans hp.symm))
            subst q
            obtain ⟨k, lo, hi, out, t, reply, seq⟩ :=
              first_reply_between_invokes run client (stepOfIdx_strictMono r N order) call₁ call₂
            obtain ⟨l, index, el⟩ := exists_idx_of_respond r (hi.trans (stepOfIdx_lt r N j)) reply
            have matching : (⟨p.val, (node (r.stateAt k) p).opSeq⟩ : Key) = key₁ := by
              cases key₁
              simp_all
            refine ⟨l, (stepOfIdx_lt_iff r N).mp ?_, (stepOfIdx_lt_iff r N).mp ?_, ?_⟩
            · rwa [index]
            · rwa [index]
            · unfold ObservedResponse
              rw [el, matching]
              exact ⟨rfl, rfl⟩

private theorem selection_of_wellFormed {I O : Type} {h : History I O} (wf : WellFormed h) :
    ∃ ops : List (Chosen h), Selection h ops := by
  classical
  let replies := (Finset.univ.filter (fun j : Fin h.length => (h.get j).isInvocation = false)).toList
  have isReply (j : {j // j ∈ replies}) : (h.get j.val).isInvocation = false := by
    simpa [replies] using j.property
  have call (j : {j // j ∈ replies}) :
      ∃ a : Chosen h, a.Valid ∧ a.response = some j.val := by
    obtain ⟨i, lt, key, invoke⟩ := wf.2.1 j.val (isReply j)
    cases hj : h.get j.val with
    | invoke => have kind := isReply j; rw [hj] at kind; cases kind
    | respond k out =>
        cases hi : h.get i with
        | respond => rw [hi] at invoke; cases invoke
        | invoke k' inp =>
            simp only [hi, hj, Event.key] at key
            subst k'
            exact ⟨⟨k, inp, out, i, some j.val⟩, ⟨hi, lt, hj⟩, rfl⟩
  let chosen j := Classical.choose (call j)
  have spec (j : {j // j ∈ replies}) := Classical.choose_spec (call j)
  let ops := replies.attach.map chosen
  refine ⟨ops, wf, ?_, ?_, ?_⟩
  · intro a mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    exact (spec j).1
  · change ((replies.attach.map chosen).map Chosen.invocation).Nodup
    rw [List.map_map]
    apply List.Nodup.map_on _ (List.Nodup.attach (Finset.nodup_toList _))
    intro j _ l _ same
    have key (x : {j // j ∈ replies}) : (h.get x.val).key = (chosen x).key :=
      ((chosen_response_iff wf (spec x).1 x.val).mpr (spec x).2).1
    have keys : (chosen j).key = (chosen l).key := by
      have first := (spec j).1.1
      have second := (spec l).1.1
      change (chosen j).invocation = (chosen l).invocation at same
      rw [same, second] at first
      exact congrArg Event.key first.symm
    exact Subtype.ext (wf.1 _ _ ((key j).trans (keys.trans (key l).symm))
      ((isReply j).trans (isReply l).symm))
  · intro j kind
    have mem : j ∈ replies := by simpa [replies, List.get_eq_getElem] using kind
    let index : {j // j ∈ replies} := ⟨j, mem⟩
    exact List.mem_map.mpr ⟨chosen index, List.mem_map.mpr
      ⟨index, List.mem_attach _ _, rfl⟩, (spec index).2⟩

private theorem alive_without_stop
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    {i : Fin n} (noStop : ∀ j cfg, r.events.get? j ≠ some (.stop i, cfg)) :
    ∀ k, (node (r.stateAt k) i).stopped = false := by
  intro k
  induction k with
  | zero =>
      have start := run.1 (.inl i)
      change node r.start i = initState v0 at start
      change (node r.start i).stopped = false
      rw [start]
      rfl
  | succ k ih =>
      cases hit : r.events.get? k with
      | none => simpa only [Path.stateAt, hit] using ih
      | some pair =>
          obtain ⟨a, cfg⟩ := pair
          rw [Path.stateAt, hit]
          rcases node_step_of_exec run hit i with ⟨_, same⟩ | ⟨_, step⟩
          · rw [same]
            exact ih
          · by_cases stop : ∃ j, a = .stop j
            · obtain ⟨j, rfl⟩ := stop
              have eq : j = i := step.1
              subst j
              exact (noStop k cfg hit).elim
            · exact (node_nonstop_preserves_flag step (fun j eq => stop ⟨j, eq⟩)).trans ih

private theorem prefixHistory_isPrefix (r : Path (ABDConfig n Val) (ABDAct n Val))
    {i j : Nat} (bound : i ≤ j) : prefixHistory r i <+: prefixHistory r j := by
  induction bound with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans (List.prefix_append ..)

private theorem no_input_after_join
    {p s e : Path (ABDConfig n Val) (ABDAct n Val)}
    {xs : List (ABDAct n Val × ABDConfig n Val)}
    (join : Path.FairJoin (tasks v0 writer) p xs s e)
    (noInput : s.inputs (network v0 writer) = Word.ofList [])
    {k a t} (hit : e.events.get? k = some (a, t))
    (input : inputRole (network v0 writer) a = true) :
    k < xs.length := by
  by_contra! past
  let j := k - xs.length
  have index : xs.length + j = k := by dsimp [j]; omega
  have suffix : s.events.get? j = some (a, t) := by
    rw [join.path_eq, ← index, Path.join, Word.prepend_get?_add] at hit
    exact hit
  have action : s.actions.get? (s.events.count (fun e => some e.1) j) = some a :=
    Word.filterMap_at_count _ _ (by simp [suffix])
  have selected : (s.actions.get? (s.events.count (fun e => some e.1) j)).bind
      (Option.guard (inputRole (network v0 writer))) = some a := by
    rw [action]
    simp [Option.guard, input]
  have impossible := Word.filterMap_at_count _ _ selected
  change (s.inputs (network v0 writer)).get? _ = some a at impossible
  rw [noInput] at impossible
  cases impossible

private theorem invocation_input (i : Fin n) (inp : RegInput Val) :
    inputRole (network v0 writer) (.invoke i inp) = true := by
  simp [inputRole, network, PointToPoint.network, familyProduct, familyRole,
    PointToPoint.family_role, PointToPoint.role, PointToPoint.control, listener]
  split_ifs with hOut hInt
  · obtain ⟨j, eq⟩ := hOut; split_ifs at eq
  · obtain ⟨j, eq⟩ := hInt; split_ifs at eq
  · rfl

private theorem stop_input (i : Fin n) :
    inputRole (network v0 writer) (.stop i) = true := by
  simp [inputRole, network, PointToPoint.network, familyProduct, familyRole,
    PointToPoint.family_role, PointToPoint.role, PointToPoint.control, listener]
  split_ifs with hOut hInt
  · obtain ⟨j, eq⟩ := hOut; split_ifs at eq
  · obtain ⟨j, eq⟩ := hInt; split_ifs at eq
  · rfl

private theorem completed_extension
    {xs : List (ABDAct n Val × ABDConfig n Val)} {start : ABDConfig n Val}
    (run : (Path.ofList start xs).IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer (Path.ofList start xs))
    (stops : ∀ j i t, (Path.ofList start xs).events.get? j ≠ some (.stop i, t)) :
    ∃ h : History (RegInput Val) (RegOutput Val), ∃ ops : List (Chosen h),
      Linearization registerStep v0 h ops ∧
      prefixHistory (Path.ofList start xs) xs.length <+: h := by
  classical
  let p := Path.ofList start xs
  obtain ⟨s, e, joined, noInput⟩ := fair_execution_extension (tasks v0 writer) run rfl
  have initial : e.start = p.start := by rw [joined.path_eq]; rfl
  have retained j (before : j < xs.length) :
      e.events.get? j = p.events.get? j := by
    rw [joined.path_eq]
    exact Path.join_event_lt p s rfl before
  have noInvoke {k i inp t} (hit : e.events.get? k = some (.invoke i inp, t)) :
      k < xs.length := no_input_after_join joined noInput hit (invocation_input i inp)
  have wf : SWMRWellFormedClient writer e := by
    intro k i inp t hit
    have earlier := noInvoke hit
    have same := Path.stateAt_eq_of_prefix initial k
      (fun j before => retained j (before.trans earlier))
    rw [same]
    exact client k i inp t ((retained k earlier).symm.trans hit)
  have allAlive : AliveSet e Finset.univ := by
    intro i _
    apply alive_without_stop joined.execution.1
    intro k t hit
    have before := no_input_after_join joined noInput hit (stop_input i)
    exact stops k i t ((retained k before).symm.trans hit)
  have majority : n < 2 * (Finset.univ : Finset (Fin n)).card := by
    have : 0 < n := Nat.zero_lt_of_lt writer.isLt
    simp
    omega
  let AnswerBefore (j m : Nat) :=
    ∀ i inp t, e.events.get? j = some (.invoke i inp, t) →
      ∃ k < m, ∃ out cfg, e.events.get? k = some (.respond i out, cfg) ∧
        (node (e.stateAt k) i).opSeq = (node (e.stateAt j) i).opSeq
  have eventually (j : Fin xs.length) : ∃ m, AnswerBefore j.val m := by
    by_cases call : ∃ i inp t, e.events.get? j.val = some (.invoke i inp, t)
    · obtain ⟨i, inp, t, hit⟩ := call
      obtain ⟨k, _, out, cfg, reply, seq⟩ := abd_swmr_invocation_eventually_matched
        joined.execution wf majority allAlive (Finset.mem_univ i) hit
      refine ⟨k + 1, ?_⟩
      intro q arg u other
      rw [hit] at other
      cases other
      exact ⟨k, Nat.lt_succ_self k, out, cfg, reply, seq⟩
    · exact ⟨0, fun i inp t hit => (call ⟨i, inp, t, hit⟩).elim⟩
  let length (j : Fin xs.length) := Classical.choose (eventually j)
  let N := xs.length + Finset.univ.sup length
  have complete : AllCompleted (prefixHistory e N) := by
    intro j kind
    cases evt : (prefixHistory e N).get j with
    | respond => rw [evt] at kind; cases kind
    | invoke key inp =>
        obtain ⟨i, t, process, seq, hit⟩ := (histEvent_at_stepOfIdx e N j).1 key inp evt
        let k : Fin xs.length := ⟨stepOfIdx e N j, noInvoke hit⟩
        have cut : length k ≤ N :=
          (Finset.le_sup (f := length) (Finset.mem_univ k)).trans (Nat.le_add_left ..)
        obtain ⟨l, earlier, out, cfg, reply, sameSeq⟩ :=
          Classical.choose_spec (eventually k) i inp t hit
        obtain ⟨idx, _, event⟩ := exists_idx_of_respond e (earlier.trans_le cut) reply
        have keyEq : (⟨i.val, (node (e.stateAt l) i).opSeq⟩ : Key) = key := by
          cases key
          exact Key.mk.injEq .. |>.mpr ⟨process, sameSeq.trans seq⟩
        refine ⟨idx, ?_⟩
        unfold ObservedResponse
        rw [event, keyEq]
        exact ⟨rfl, rfl⟩
  obtain ⟨selected, selection⟩ := selection_of_wellFormed
    (abd_swmr_prefix_wellFormed joined.execution.1 wf N)
  obtain ⟨ops, lin⟩ := abd_swmr_linearizable joined.execution.1 wf N
    ⟨selected, selection, complete⟩
  refine ⟨prefixHistory e N, ops, lin, ?_⟩
  change prefixHistory p xs.length <+: prefixHistory e N
  rw [← history_prefix_eq initial retained]
  exact prefixHistory_isPrefix e (Nat.le_add_right ..)

/-- Every finite client history of SWMR ABD is linearizable, including a
history with an unfinished write that has already been observed by a reader.
Only the continuation of the stop-free replay uses fairness. -/
theorem abd_swmr_crash_prefix_interval
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (run : r.IsExecution (network v0 writer))
    (client : SWMRWellFormedClient writer r) (N : Nat) :
    ∃ points : List (Placed (prefixHistory r N)),
      IntervalWitness registerStep v0 (prefixHistory r N) points := by
  obtain ⟨xs, replay, replayClient, stops, history⟩ := abd_swmr_stop_free_history run client N
  obtain ⟨h, ops, linear, initialSegment⟩ := completed_extension replay replayClient stops
  rw [← history, List.prefix_iff_eq_take.mp initialSegment]
  exact intervalWitness_take (interval_complete linear) _

/-- Under the strict-majority bound, every well-formed call at a nonfailed
port receives its matching reply. The failure set may include a port only
once, irrespective of how often its stop input is delivered. -/
theorem abd_swmr_client_progress
    {r : Path (ABDConfig n Val) (ABDAct n Val)} (fair : r.IsFairExecution (tasks v0 writer))
    (client : SWMRWellFormedClient writer r) {failed : Finset (Fin n)} {f : Nat}
    (bound : failed.card ≤ f) (majority : 2 * f < n)
    (containsStops : ∀ j i t, r.events.get? j = some (.stop i, t) → i ∈ failed)
    {k i inp t} (correct : i ∉ failed) (call : r.events.get? k = some (.invoke i inp, t)) :
    ∃ j > k, ∃ out cfg, r.events.get? j = some (.respond i out, cfg) ∧
      (node (r.stateAt j) i).opSeq = (node (r.stateAt k) i).opSeq := by
  let alive := (Finset.univ : Finset (Fin n)) \ failed
  have count : alive.card = n - failed.card := by
    simp [alive, Finset.card_sdiff_of_subset (Finset.subset_univ failed)]
  have live j (member : j ∈ alive) : j ∉ failed := (Finset.mem_sdiff.mp member).2
  have survivor : AliveSet r alive := fun j member =>
    alive_without_stop fair.1 (fun l cfg hit => live j member (containsStops l j cfg hit))
  exact abd_swmr_invocation_eventually_matched fair client
    (by rw [count]; omega) survivor (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, correct⟩) call

end DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
