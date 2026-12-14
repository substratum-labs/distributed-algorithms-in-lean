import DistributedAlgorithms.IOA.ReorderingEfficiency

open DistributedAlgorithms.IOA.ReorderingEfficiency

#check Step
#check textbook_no_uniform_recovery
#print axioms textbook_no_uniform_recovery
#print axioms Path.retain
#print axioms Path.replay
#print axioms Path.positive_before_receive
#print axioms MessageExtension.recovery
#print axioms exists_hard_complete
#print axioms FairService.countSafe
#print axioms FairService.freshDrain
#print axioms textbook_no_uniform_recovery_on_fair_runs

open DistributedAlgorithms.IOA.BoundedHeader (Action Protocol)

private def endpoints : Protocol Unit Unit Unit Bool Bool where
  senderStart := ()
  receiverStart := ()
  submit _ _ _ := True
  emit _ _ _ := True
  sendForward _ _ _ := True
  receiveForward _ _ _ := True
  sendBack _ _ _ := True
  receiveBack _ _ _ := True
  senderLocal _ _ := True
  receiverLocal _ _ := True

private def old : Config Unit Unit Bool Bool :=
  { initial endpoints with
    forward := fun p => if p then 1 else 0
    back := fun _ => 1 }

private def afterReceive : Config Unit Unit Bool Bool :=
  { old with forward := fun _ => 0 }

/- One physical reception spends the only occurrence. Reordering does not
allow a second use of that same occurrence. -/
example : Step endpoints old (.receiveForward true) afterReceive := by
  have step := Step.receiveForward (P := endpoints) old true () (by decide) trivial
  have cleared : Function.update old.forward true (old.forward true - 1) = (fun _ => 0) := by
    funext p
    cases p <;> decide
  simpa only [afterReceive, cleared] using step

example : ¬ ∃ d, Step endpoints afterReceive (.receiveForward true) d := by
  rintro ⟨d, h⟩
  cases h with
  | receiveForward _ _ positive _ => exact (Nat.lt_irrefl 0) positive

/- The old copy is available for the replay proof but is excluded from the
best-case recovery test. Pending acknowledgements remain available. -/
example : ¬ ∃ d, Step endpoints old.withoutForward (.receiveForward true) d := by
  rintro ⟨d, h⟩
  cases h with
  | receiveForward _ _ positive _ => exact (Nat.lt_irrefl 0) positive

example : ∃ d, Step endpoints old.withoutForward (.receiveBack true) d :=
  ⟨_, .receiveBack _ true () (by decide) trivial⟩

example : forwardCost ([.receiveBack false, .receiveForward true, .receiveBack true,
    .receiveForward true, .receiveForward false, .emit ()] : List (Action Unit Bool Bool)) = 3 := by
  decide

example : demand true ([.receiveBack true, .receiveForward true, .receiveForward true,
    .receiveForward false] : List (Action Unit Bool Bool)) = 2 := by
  decide

/- An unbounded-tag protocol supplies an inhabited state-sensitive fair
service. When quiescent it may idle forever. With pending work, idling
forever cannot satisfy the same fairness predicate. -/
private abbrev CounterConfig := Config Nat (Nat × Bool) Nat Unit

private def counterProtocol : Protocol Nat (Nat × Bool) Unit Nat Unit where
  senderStart := 0
  receiverStart := (0, false)
  submit s _ s' := s' = s + 1
  emit r _ r' := r.2 = true ∧ r' = (r.1 + 1, false)
  sendForward s p s' := p < s ∧ s' = s
  receiveForward r p r' := p = r.1 ∧ r' = (r.1, true)
  sendBack _ _ _ := False
  receiveBack _ _ _ := False
  senderLocal _ _ := False
  receiverLocal _ _ := False

private structure CounterInvariant (c : CounterConfig) : Prop where
  sentCount : c.sender = c.submitted
  deliveredCount : c.receiver.1 = c.delivered
  safe : c.delivered ≤ c.submitted
  ready : c.receiver.2 = true → c.delivered < c.submitted
  originated : ∀ p, 0 < c.forward p → p < c.submitted

private theorem counterStep {c d : CounterConfig} {a}
    (h : Step counterProtocol c a d) (good : CounterInvariant c) :
    CounterInvariant d := by
  obtain ⟨sentCount, deliveredCount, safe, ready, originated⟩ := good
  cases h with
  | submit m s hs =>
      change s = c.sender + 1 at hs
      refine ⟨by rw [hs, sentCount], deliveredCount, ?_, ?_, ?_⟩
      · exact safe.trans (Nat.le_succ _)
      · intro h
        exact (ready h).trans_le (Nat.le_succ _)
      · intro p hp
        exact (originated p hp).trans_le (Nat.le_succ _)
  | emit m r hr =>
      change c.receiver.2 = true ∧ r = (c.receiver.1 + 1, false) at hr
      obtain ⟨h, rfl⟩ := hr
      have waiting := ready h
      exact ⟨sentCount, congrArg (· + 1) deliveredCount, waiting, by simp, originated⟩
  | sendForward p s hs =>
      change p < c.sender ∧ s = c.sender at hs
      obtain ⟨tag, rfl⟩ := hs
      refine ⟨sentCount, deliveredCount, safe, ready, fun q hq => ?_⟩
      by_cases eq : q = p
      · subst q
        exact tag.trans_eq sentCount
      · exact originated q (by simpa [Function.update_of_ne eq] using hq)
  | receiveForward p r pos hs =>
      change p = c.receiver.1 ∧ r = (c.receiver.1, true) at hs
      obtain ⟨tag, rfl⟩ := hs
      refine ⟨sentCount, deliveredCount, safe, fun _ => ?_, fun q hq => ?_⟩
      · change c.delivered < c.submitted
        exact deliveredCount ▸ tag ▸ originated p pos
      · by_cases eq : q = p
        · subst q
          exact originated p pos
        · exact originated q (by simpa [Function.update_of_ne eq] using hq)
  | sendBack p r impossible => exact False.elim impossible
  | receiveBack p r _ impossible => exact False.elim impossible
  | senderLocal r impossible => exact False.elim impossible
  | receiverLocal r impossible => exact False.elim impossible
  | idle => exact ⟨sentCount, deliveredCount, safe, ready, originated⟩

private theorem counterPath {c d : CounterConfig} {as}
    (path : Path counterProtocol c as d) (good : CounterInvariant c) :
    CounterInvariant d := by
  induction path with
  | nil => exact good
  | cons h _ ih => exact ih (counterStep h good)

private theorem counterReachable {c : CounterConfig} (hc : Reachable counterProtocol c) :
    CounterInvariant c := by
  obtain ⟨_, path⟩ := hc
  exact counterPath path ⟨rfl, rfl, by decide, by decide, fun _ positive =>
    False.elim ((Nat.lt_irrefl 0) positive)⟩

private def idleCounter (c : CounterConfig) : RunFrom counterProtocol c where
  state _ := c
  event _ := .idle
  start := rfl
  step _ := .idle c

private def prependCounter {c d : CounterConfig} {a} (step : Step counterProtocol c a d)
    (tail : RunFrom counterProtocol d) : RunFrom counterProtocol c where
  state
    | 0 => c
    | n + 1 => tail.state n
  event
    | 0 => a
    | n + 1 => tail.event n
  start := rfl
  step
    | 0 => by
        change Step counterProtocol c a (tail.state 0)
        rw [tail.start]
        exact step
    | n + 1 => tail.step n

private theorem counterDrains (fuel : Nat) {c : CounterConfig} (good : CounterInvariant c)
    (remaining : c.submitted - c.delivered ≤ fuel) :
    ∃ r : RunFrom counterProtocol c,
      (∀ t, (r.state t).submitted = c.submitted) ∧
      ∃ t, ∀ n ≥ t, (r.state n).complete := by
  induction fuel generalizing c with
  | zero =>
      refine ⟨idleCounter c, fun _ => rfl, 0, fun _ _ => ?_⟩
      change c.submitted = c.delivered
      have := good.safe
      omega
  | succ fuel ih =>
      by_cases done : c.complete
      · exact ⟨idleCounter c, fun _ => rfl, 0, fun _ _ => done⟩
      · have next : c.receiver.1 < c.sender := by
          have := good.safe
          have := good.sentCount
          have := good.deliveredCount
          change c.submitted ≠ c.delivered at done
          omega
        let p := c.receiver.1
        let sent := { c with forward := Function.update c.forward p (c.forward p + 1) }
        let got := { sent with
          receiver := (p, true)
          forward := Function.update sent.forward p (sent.forward p - 1) }
        let out := { got with receiver := (p + 1, false), delivered := got.delivered + 1 }
        have send : Step counterProtocol c (.sendForward p) sent :=
          .sendForward c p c.sender ⟨next, rfl⟩
        have recv : Step counterProtocol sent (.receiveForward p) got :=
          .receiveForward sent p (p, true) (by simp [sent]) ⟨rfl, rfl⟩
        have emit : Step counterProtocol got (.emit ()) out :=
          .emit got () (p + 1, false) ⟨rfl, rfl⟩
        have good' := counterStep emit (counterStep recv (counterStep send good))
        obtain ⟨tail, hs, u, hu⟩ := ih good' (by
          change c.submitted - (c.delivered + 1) ≤ fuel
          omega)
        refine ⟨prependCounter send (prependCounter recv (prependCounter emit tail)), ?_,
          u + 3, ?_⟩
        · intro t
          rcases t with _ | _ | _ | t
          · rfl
          · rfl
          · rfl
          · exact hs t
        · intro t ht
          rcases t with _ | _ | _ | t
          · omega
          · omega
          · omega
          · exact hu t (by omega)

private theorem stepSubmitted {c d : CounterConfig} {a}
    (step : Step counterProtocol c a d) : c.submitted ≤ d.submitted := by
  cases step <;> simp

private theorem counterSubmitted {c : CounterConfig} (r : RunFrom counterProtocol c) (t : Nat) :
    c.submitted ≤ (r.state t).submitted := by
  induction t with
  | zero => rw [r.start]
  | succ t ih => exact ih.trans (stepSubmitted (r.step t))

private def cofinalComplete {c : CounterConfig} (r : RunFrom counterProtocol c) : Prop :=
  ∀ n, ∃ t ≥ n, (r.state t).complete

example : FairService counterProtocol cofinalComplete := by
  constructor
  · intro c hc
    have good := counterReachable hc
    have fresh : CounterInvariant c.withoutForward :=
      ⟨good.sentCount, good.deliveredCount, good.safe, good.ready,
        fun _ positive => False.elim ((Nat.lt_irrefl 0) positive)⟩
    obtain ⟨r, hs, cut, onward⟩ := counterDrains _ fresh (Nat.le_refl _)
    exact ⟨r, fun n => ⟨max n cut, le_max_left _ _, onward _ (le_max_right _ _)⟩, hs⟩
  · intro c hc r _ t
    obtain ⟨_, path⟩ := r.finite_cut counterProtocol t
    exact (counterPath path (counterReachable hc)).safe
  · intro c _ r fair
    obtain ⟨t, _, complete⟩ := fair 0
    exact ⟨t, complete ▸ counterSubmitted r t⟩

example : cofinalComplete (idleCounter (initial counterProtocol)) :=
  fun n => ⟨n, Nat.le_refl _, rfl⟩

example : ¬ cofinalComplete
    (idleCounter { initial counterProtocol with sender := 1, submitted := 1 }) := by
  intro fair
  obtain ⟨_, _, complete⟩ := fair 0
  change (1 : Nat) = 0 at complete
  omega

/- An infinite forward alphabet can actually meet budget one. The fresh
counter value closes the next submission without using any old packets. -/
example (c : CounterConfig) (hc : Reachable counterProtocol c) (complete : c.complete) (m : Unit) :
    MessageExtension counterProtocol c 1 m := by
  have good := counterReachable hc
  let p := c.receiver.1
  have index : p = c.sender := by
    have := good.sentCount
    have := good.deliveredCount
    change c.submitted = c.delivered at complete
    change c.receiver.1 = c.sender
    omega
  let start := c.withoutForward
  let pending := { start with sender := start.sender + 1, submitted := start.submitted + 1 }
  let sent := { pending with forward := Function.update pending.forward p (pending.forward p + 1) }
  let got := { sent with
    receiver := (p, true)
    forward := Function.update sent.forward p (sent.forward p - 1) }
  let out := { got with receiver := (p + 1, false), delivered := got.delivered + 1 }
  have submit : Step counterProtocol start (.submit m) pending := .submit _ _ _ rfl
  have send : Step counterProtocol pending (.sendForward p) sent :=
    .sendForward _ _ _ ⟨by change p < c.sender + 1; omega, rfl⟩
  have recv : Step counterProtocol sent (.receiveForward p) got :=
    .receiveForward _ _ _ (by simp [sent]) ⟨rfl, rfl⟩
  have emit : Step counterProtocol got (.emit m) out := .emit _ _ _ ⟨rfl, rfl⟩
  exact ⟨_, out, .cons submit (.cons send (.cons recv (.cons emit (.nil _)))), by simp [forwardCost], rfl⟩
