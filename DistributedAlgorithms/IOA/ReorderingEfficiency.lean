import DistributedAlgorithms.IOA.BoundedHeader

/-!
# Best-case recovery over nonduplicating links

The forward buffer counts separately sent copies of each packet value. A receive
consumes one copy. Packet order is unrestricted. An occurrence that is never
chosen is lost. Endpoints only see their local state and the packet value.
-/

namespace DistributedAlgorithms.IOA.ReorderingEfficiency

open BoundedHeader (Action Protocol)

variable {S R M F B : Type} [DecidableEq F] [DecidableEq B]

/-- The counts refer to occurrences and are unavailable to the endpoints. -/
structure Config (S R F B : Type) where
  sender : S
  receiver : R
  forward : F → Nat
  back : B → Nat
  submitted : Nat
  delivered : Nat

def initial (P : Protocol S R M F B) : Config S R F B :=
  ⟨P.senderStart, P.receiverStart, fun _ => 0, fun _ => 0, 0, 0⟩

def Config.withoutForward (c : Config S R F B) : Config S R F B :=
  { c with forward := fun _ => 0 }

def Config.retain (c : Config S R F B) (reserve : F → Nat) : Config S R F B :=
  { c with forward := fun p => c.forward p + reserve p }

def Config.complete (c : Config S R F B) : Prop :=
  c.submitted = c.delivered

variable (P : Protocol S R M F B)

/-- Both physical wires are unordered and consumptive. -/
inductive Step : Config S R F B → Action M F B → Config S R F B → Prop
  | submit (c) (m : M) (s) : P.submit c.sender m s →
      Step c (.submit m) { c with sender := s, submitted := c.submitted + 1 }
  | emit (c) (m : M) (r) : P.emit c.receiver m r →
      Step c (.emit m) { c with receiver := r, delivered := c.delivered + 1 }
  | sendForward (c) (p : F) (s) : P.sendForward c.sender p s →
      Step c (.sendForward p)
        { c with sender := s, forward := Function.update c.forward p (c.forward p + 1) }
  | receiveForward (c) (p : F) (r) : 0 < c.forward p →
      P.receiveForward c.receiver p r → Step c (.receiveForward p)
        { c with receiver := r, forward := Function.update c.forward p (c.forward p - 1) }
  | sendBack (c) (p : B) (r) : P.sendBack c.receiver p r →
      Step c (.sendBack p)
        { c with receiver := r, back := Function.update c.back p (c.back p + 1) }
  | receiveBack (c) (p : B) (s) : 0 < c.back p →
      P.receiveBack c.sender p s → Step c (.receiveBack p)
        { c with sender := s, back := Function.update c.back p (c.back p - 1) }
  | senderLocal (c) (s) : P.senderLocal c.sender s →
      Step c .senderLocal { c with sender := s }
  | receiverLocal (c) (r) : P.receiverLocal c.receiver r →
      Step c .receiverLocal { c with receiver := r }
  | idle (c) : Step c .idle c

inductive Path : Config S R F B → List (Action M F B) → Config S R F B → Prop
  | nil (c) : Path c [] c
  | cons {c d e a as} : Step P c a d → Path d as e → Path c (a :: as) e

def Reachable (c : Config S R F B) : Prop :=
  ∃ events, Path P (initial P) events c

theorem Path.append {c d e : Config S R F B} {as bs}
    (a : Path P c as d) (b : Path P d bs e) : Path P c (as ++ bs) e := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem Reachable.extend {c d : Config S R F B} {as}
    (h : Reachable P c) (path : Path P c as d) : Reachable P d := by
  obtain ⟨before, prior⟩ := h
  exact ⟨before ++ as, prior.append P path⟩

private theorem update_add (a b : F → Nat) (p : F) (n m : Nat)
    (h : m = n + b p) :
    (fun q => Function.update a p n q + b q) =
      Function.update (fun q => a q + b q) p m := by
  funext q
  by_cases eq : q = p
  · subst q
    simp [h]
  · simp [Function.update_of_ne eq]

/-- A schedule that spends only fresh forward sends can also run with
an untouched multiset of previously sent copies. -/
theorem Step.retain {c d : Config S R F B} {a} (h : Step P c a d) (reserve : F → Nat) :
    Step P (c.retain reserve) a (d.retain reserve) := by
  cases h with
  | sendForward p s send =>
      have eq := update_add c.forward reserve p (c.forward p + 1)
        (c.forward p + reserve p + 1) (by omega)
      simpa only [Config.retain, eq] using
        (Step.sendForward (P := P) (c.retain reserve) p s send)
  | receiveForward p r pos recv =>
      have eq := update_add c.forward reserve p (c.forward p - 1)
        (c.forward p + reserve p - 1) (by omega)
      simpa only [Config.retain, eq] using
        (Step.receiveForward (P := P) (c.retain reserve) p r
          (show 0 < c.forward p + reserve p by omega) recv)
  | submit m s hs => exact .submit _ m s hs
  | emit m r hr => exact .emit _ m r hr
  | sendBack p r hs => exact .sendBack _ p r hs
  | receiveBack p s hav hs => exact .receiveBack _ p s hav hs
  | senderLocal s hs => exact .senderLocal _ s hs
  | receiverLocal r hs => exact .receiverLocal _ r hs
  | idle => exact .idle _

theorem Path.retain {c d : Config S R F B} {as}
    (h : Path P c as d) (reserve : F → Nat) :
    Path P (c.retain reserve) as (d.retain reserve) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (step.retain P reserve) ih

omit [DecidableEq F] [DecidableEq B] in
@[simp] theorem Config.retain_withoutForward (c : Config S R F B) :
    c.withoutForward.retain c.forward = c := by
  simp [Config.withoutForward, Config.retain]


/-- The physical cost counts only forward receptions. -/
def forwardCost : List (Action M F B) → Nat
  | [] => 0
  | .receiveForward _ :: as => 1 + forwardCost as
  | _ :: as => forwardCost as

/-- The exact multiplicity that must be available for receiver replay. -/
def demand (p : F) : List (Action M F B) → Nat
  | [] => 0
  | .receiveForward q :: as => (if p = q then 1 else 0) + demand p as
  | _ :: as => demand p as

omit [DecidableEq B] in
theorem demand_le_cost (p : F) (as : List (Action M F B)) :
    demand p as ≤ forwardCost as := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
      cases a <;> simp_all [forwardCost, demand]
      split <;> omega

/-- Replay the receiver, using one preexisting occurrence for every forward
receive and freezing the sender and the number of application submissions. -/
theorem Path.replay {c d : Config S R F B} {as} (h : Path P c as d)
    (x : Config S R F B) (receiver : x.receiver = c.receiver)
    (delivered : x.delivered = c.delivered) (enough : ∀ p, demand p as ≤ x.forward p) :
    ∃ bs y, Path P x bs y ∧ y.submitted = x.submitted ∧
      y.receiver = d.receiver ∧ y.delivered = d.delivered := by
  induction h generalizing x with
  | nil => exact ⟨[], x, .nil _, rfl, receiver, delivered⟩
  | @cons c c' d a as step rest ih =>
      cases step with
      | submit m s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | sendForward p s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | receiveBack p s hp hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | senderLocal s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | idle => exact ih x receiver delivered (by simpa [demand] using enough)
      | emit m r hs =>
          let x' := { x with receiver := r, delivered := x.delivered + 1 }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl (congrArg (· + 1) delivered) (by simpa [x', demand] using enough)
          exact ⟨.emit m :: bs, y, .cons (.emit x m r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | sendBack p r hs =>
          let x' := { x with receiver := r, back := Function.update x.back p (x.back p + 1) }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl delivered (by simpa [x', demand] using enough)
          exact ⟨.sendBack p :: bs, y,
            .cons (.sendBack x p r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | receiverLocal r hs =>
          let x' := { x with receiver := r }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl delivered (by simpa [x', demand] using enough)
          exact ⟨.receiverLocal :: bs, y,
            .cons (.receiverLocal x r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | receiveForward p r hav hs =>
          let x' := { x with
            receiver := r
            forward := Function.update x.forward p (x.forward p - 1) }
          have pos : 0 < x.forward p := by
            have hp := enough p
            simp [demand] at hp
            omega
          have enough' (q : F) : demand q as ≤ x'.forward q := by
            have hq := enough q
            by_cases eq : q = p
            · subst q
              simp [demand] at hq
              simp [x']
              omega
            · simpa [demand, x', Function.update_of_ne eq, eq] using hq
          obtain ⟨bs, y, tail, hs', hr, hd⟩ := ih x' rfl delivered enough'
          exact ⟨.receiveForward p :: bs, y,
            .cons (.receiveForward x p r pos (receiver.symm ▸ hs)) tail, hs', hr, hd⟩

/-- A demanded packet on an initially empty wire must occur in a positive
buffer at some finite cut, before any legal reception can consume it. -/
theorem Path.positive_before_receive {c d : Config S R F B} {as}
    (h : Path P c as d) (p : F) (uses : 0 < demand p as) :
    ∃ bs e, Path P c bs e ∧ 0 < e.forward p := by
  induction h with
  | nil => simp [demand] at uses
  | @cons c c' d a as step rest ih =>
      by_cases ht : 0 < demand p as
      · obtain ⟨bs, e, pre, pos⟩ := ih ht
        exact ⟨a :: bs, e, .cons step pre, pos⟩
      · cases step <;> simp [demand] at uses
        all_goals try omega
        rename_i q r available hr
        by_cases eq : p = q
        · subst q
          exact ⟨[], c, .nil _, available⟩
        · simp [eq] at uses
          omega


/-- A fresh continuation may use pending return packets, but every forward
reception is charged against sends after its starting cut. -/
def Recovery (c : Config S R F B) (k : Nat) : Prop :=
  ∃ as d, Path P c.withoutForward as d ∧ forwardCost as ≤ k ∧ c.delivered < d.delivered

/-- As in Lynch §22.4.3, the application interface of the continuation has
exactly one submission of the specified payload followed by its delivery. -/
def visible : List (Action M F B) → List (DataLink.QueueAction M)
  | [] => []
  | .submit m :: as => .submit m :: visible as
  | .emit m :: as => .deliver m :: visible as
  | _ :: as => visible as

def MessageExtension (c : Config S R F B) (k : Nat) (m : M) : Prop :=
  ∃ as d, Path P c.withoutForward as d ∧ forwardCost as ≤ k ∧
    visible as = [.submit m, .deliver m]

private def outputCount : List (DataLink.QueueAction M) → Nat
  | [] => 0
  | .deliver _ :: as => outputCount as + 1
  | _ :: as => outputCount as

private theorem Path.delivered_eq {c d : Config S R F B} {as} (h : Path P c as d) :
    d.delivered = c.delivered + outputCount (visible as) := by
  induction h with
  | nil => simp [visible, outputCount]
  | cons step _ ih =>
      cases step <;> simp [visible, outputCount] at * <;> omega

theorem MessageExtension.recovery {c : Config S R F B} {k : Nat} {m : M}
    (h : MessageExtension P c k m) : Recovery P c k := by
  obtain ⟨as, d, path, cost, observation⟩ := h
  have delivered := path.delivered_eq P
  rw [observation] at delivered
  simp [outputCount, Config.withoutForward] at delivered
  exact ⟨as, d, path, cost, by omega⟩

def CountSafe : Prop :=
  ∀ c, Reachable P c → c.delivered ≤ c.submitted

/-- It must be possible to finish all outstanding work without reception of any
forward packet pending at the cut. -/
def FreshDrain : Prop :=
  ∀ c, Reachable P c → ∃ as d, Path P c.withoutForward as d ∧ d.complete

private def potential [Fintype F] (k : Nat) (c : Config S R F B) : Nat :=
  ∑ p : F, min k (c.forward p)

omit [DecidableEq F] [DecidableEq B] in
private theorem potential_le [Fintype F] (k : Nat) (c : Config S R F B) :
    potential k c ≤ Fintype.card F * k := by
  unfold potential
  calc
    _ ≤ ∑ _ : F, k := Finset.sum_le_sum (fun _ _ => min_le_left _ _)
    _ = _ := by simp

omit [DecidableEq F] [DecidableEq B] in
private theorem potential_mono [Fintype F] (k : Nat) {c d : Config S R F B}
    (h : ∀ p, c.forward p ≤ d.forward p) : potential k c ≤ potential k d :=
  Finset.sum_le_sum (fun p _ => min_le_min_left k (h p))

omit [DecidableEq F] [DecidableEq B] in
private theorem potential_lt [Fintype F] (k : Nat) {c d : Config S R F B}
    (h : ∀ p, c.forward p ≤ d.forward p)
    {p : F} (below : c.forward p < k) (growth : c.forward p < d.forward p) :
    potential k c < potential k d := by
  refine Finset.sum_lt_sum (fun q _ => min_le_min_left k (h q)) ⟨p, Finset.mem_univ _, ?_⟩
  exact (min_eq_right (Nat.le_of_lt below)).symm ▸ lt_min below growth

/-- A low-cost new output at a complete cut supplies a fresh occurrence of
a packet whose old multiplicity is below the budget. Preserve this occurrence
and all previously retained packets at a finite cut. -/
private theorem recovery_grows [Fintype F] {c : Config S R F B} {k : Nat}
    (safe : CountSafe P) (hc : Reachable P c) (complete : c.complete)
    (recovery : Recovery P c k) :
    ∃ d, Reachable P d ∧ potential k c < potential k d := by
  obtain ⟨as, d, path, cost, output⟩ := recovery
  classical
  have witness : ∃ p, c.forward p < demand p as := by
    by_contra! enough
    obtain ⟨bs, e, replay, hs, _, hd⟩ := path.replay P c rfl rfl enough
    have bound := safe e (hc.extend P replay)
    rw [hs, hd, complete] at bound
    omega
  obtain ⟨p, hp⟩ := witness
  have budget := demand_le_cost p as
  obtain ⟨bs, e, pre, positive⟩ := path.positive_before_receive P p (by omega)
  have retained := pre.retain P c.forward
  rw [Config.retain_withoutForward] at retained
  refine ⟨e.retain c.forward, hc.extend P retained, potential_lt k (p := p) (fun q => ?_) ?_ ?_⟩
  · change c.forward q ≤ e.forward q + c.forward q
    omega
  · omega
  · change c.forward p < e.forward p + c.forward p
    omega

/-- Every proposed cap has a reachable complete cut from which all fresh
continuations that deliver something exceed the cap. -/
theorem exists_hard_complete [Fintype F] (safe : CountSafe P) (drain : FreshDrain P)
    (k : Nat) : ∃ c, Reachable P c ∧ c.complete ∧ ¬ Recovery P c k := by
  classical
  let possible (n : Nat) := ∃ c, Reachable P c ∧ potential k c = n
  have zero : possible 0 := ⟨initial P, ⟨[], .nil _⟩, by simp [potential, initial]⟩
  obtain ⟨c, hc, cap⟩ := Nat.findGreatest_spec
    (P := possible) (Nat.zero_le (Fintype.card F * k)) zero
  obtain ⟨as, d, path, complete⟩ := drain c hc
  let e := d.retain c.forward
  have path' := path.retain P c.forward
  rw [Config.retain_withoutForward] at path'
  have he : Reachable P e := hc.extend P path'
  refine ⟨e, he, complete, fun cheap => ?_⟩
  have mono : potential k c ≤ potential k e := potential_mono k (by
    intro p
    change c.forward p ≤ d.forward p + c.forward p
    omega)
  obtain ⟨g, hg, growth⟩ := recovery_grows P safe he complete cheap
  have leCap := Nat.le_findGreatest (P := possible) (potential_le k g) ⟨g, hg, rfl⟩
  omega

/-- Lynch Theorem 22.11 in the count abstraction. A uniform bound for the
exact one-message continuation would bound the weaker recovery predicate. -/
theorem textbook_no_uniform_recovery [Fintype F] [Nonempty M]
    (safe : CountSafe P) (drain : FreshDrain P) :
    ¬ ∃ k, ∀ c, Reachable P c → c.complete → ∀ m, MessageExtension P c k m := by
  rintro ⟨k, bounded⟩
  obtain ⟨c, hc, complete, hard⟩ := exists_hard_complete P safe drain k
  obtain ⟨m⟩ := ‹Nonempty M›
  exact hard ((bounded c hc complete m).recovery P)


structure RunFrom (c : Config S R F B) where
  state : Nat → Config S R F B
  event : Nat → Action M F B
  start : state 0 = c
  step : ∀ t, Step P (state t) (event t) (state (t + 1))

theorem RunFrom.finite_cut {c : Config S R F B} (r : RunFrom P c) (n : Nat) :
    ∃ as, Path P c as (r.state n) := by
  induction n with
  | zero => exact ⟨[], r.start.symm ▸ Path.nil c⟩
  | succ n ih =>
      obtain ⟨as, path⟩ := ih
      exact ⟨as ++ [r.event n], path.append P (.cons (r.step n) (.nil _))⟩

def RunFrom.retain {c : Config S R F B} (r : RunFrom P c) (reserve : F → Nat) :
    RunFrom P (c.retain reserve) where
  state t := (r.state t).retain reserve
  event := r.event
  start := congrArg (·.retain reserve) r.start
  step t := (r.step t).retain P reserve

/-- Fair continuations admit finite losses: after every reachable cut we can
stop submitting and ignore all forward packets pending at the cut. Fairness
can depend on the execution states as well as the actions. Count safety and delivery progress apply on fair runs.
The continuation premise records the environment fact used in Theorem 22.11. -/
structure FairService (fair : ∀ {c}, RunFrom P c → Prop) : Prop where
  continueAfterLoss : ∀ c, Reachable P c → ∃ r : RunFrom P c.withoutForward,
    fair (r.retain P c.forward) ∧ ∀ t, (r.state t).submitted = c.submitted
  safety : ∀ {c}, Reachable P c → ∀ r : RunFrom P c, fair r →
    ∀ t, (r.state t).delivered ≤ (r.state t).submitted
  progress : ∀ {c}, Reachable P c → ∀ r : RunFrom P c, fair r →
    ∃ t, c.submitted ≤ (r.state t).delivered

theorem FairService.countSafe {fair} (service : FairService P fair) : CountSafe P := by
  intro c hc
  obtain ⟨r, hf, _⟩ := service.continueAfterLoss c hc
  let framed := r.retain P c.forward
  have start := Config.retain_withoutForward c
  have atZero := service.safety (start.symm ▸ hc) framed hf 0
  simpa only [framed.start, start] using atZero

theorem FairService.freshDrain {fair} (service : FairService P fair) : FreshDrain P := by
  intro c hc
  obtain ⟨r, hf, submits⟩ := service.continueAfterLoss c hc
  let framed := r.retain P c.forward
  have start := Config.retain_withoutForward c
  obtain ⟨t, enough⟩ := service.progress (start.symm ▸ hc) framed hf
  have safe := service.safety (start.symm ▸ hc) framed hf t
  obtain ⟨as, path⟩ := r.finite_cut P t
  change c.submitted ≤ (r.state t).delivered at enough
  change (r.state t).delivered ≤ (r.state t).submitted at safe
  exact ⟨as, r.state t, path, Nat.le_antisymm (by rw [submits]; exact enough) safe⟩

/-- No fixed forward-reception budget works for each message after every
completed prefix, even if FIFO safety is only required on fair executions. -/
theorem textbook_no_uniform_recovery_on_fair_runs [Fintype F] [Nonempty M]
    {fair} (service : FairService P fair) :
    ¬ ∃ k, ∀ c, Reachable P c → c.complete → ∀ m, MessageExtension P c k m :=
  textbook_no_uniform_recovery P (service.countSafe P) (service.freshDrain P)

end DistributedAlgorithms.IOA.ReorderingEfficiency
