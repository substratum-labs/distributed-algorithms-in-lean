import DistributedAlgorithms.IOA.AsyncSessionLowerBound

namespace DistributedAlgorithms.Synchronizers.SessionProtocolBound

open NNReal
open DistributedAlgorithms.Synchronizers.SessionLowerBound

/-! ## Clock-Free FIFO Local Network Algorithms & Finite Event Traces -/

/-- Local actions at a node: channel send/receive with payload, internal step, or marked
special action for the `s`-session specification. -/
inductive LocalAction (n : Nat) (Msg IntAct : Type) where
  | send (dst : Fin n) (msg : Msg)
  | recv (src : Fin n) (msg : Msg)
  | internal (act : IntAct)
  | special (act : IntAct)
  deriving DecidableEq

/-- Global network event tagging a local action with the executing node. -/
structure NetEvent (n : Nat) (Msg IntAct : Type) where
  node : Fin n
  action : LocalAction n Msg IntAct
  deriving DecidableEq

/-- Executable special-event indicator for `HasSessions`. -/
def NetEvent.isSpecial {n : Nat} {Msg IntAct : Type} : NetEvent n Msg IntAct → Bool
  | ⟨_, .special _⟩ => true
  | _ => false

/-- Arbitrary clock-free node-local algorithm over graph `(Fin n, edge)`:
each node has an initial state, a clock-free local transition relation, and a halting
predicate, with sends/receives restricted to directed edges of `edge`. -/
structure LocalAlgorithm (n : Nat) (edge : Fin n → Fin n → Bool)
    (State Msg IntAct : Type) where
  init : Fin n → State
  step : Fin n → State → LocalAction n Msg IntAct → State → Prop
  halted : Fin n → State → Prop
  send_edge : ∀ v st dst msg st', step v st (.send dst msg) st' → edge v dst = true
  recv_edge : ∀ v st src msg st', step v st (.recv src msg) st' → edge src v = true

/-- Inductive local execution path of node `v` from `st` to `st'` along a list of actions. -/
inductive LocalRun {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (v : Fin n) :
    State → List (LocalAction n Msg IntAct) → State → Prop where
  | nil (st : State) : LocalRun alg v st [] st
  | cons {st st₁ st₂ : State} {a : LocalAction n Msg IntAct}
      {as : List (LocalAction n Msg IntAct)} :
      alg.step v st a st₁ → LocalRun alg v st₁ as st₂ → LocalRun alg v st (a :: as) st₂

/-- A local trace at node `v` is legal and terminal if it reaches a halted state from `init v`. -/
def LocalComplete {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (v : Fin n)
    (acts : List (LocalAction n Msg IntAct)) : Prop :=
  ∃ st, LocalRun alg v (alg.init v) acts st ∧ alg.halted v st

/-- Executable projection of a global event word onto node `v`'s local action sequence. -/
def nodeProj {n : Nat} {Msg IntAct : Type} (v : Fin n)
    (w : List (NetEvent n Msg IntAct)) : List (LocalAction n Msg IntAct) :=
  w.filterMap fun e => if e.node = v then some e.action else none

theorem localRun_mem_step {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    {alg : LocalAlgorithm n edge State Msg IntAct} {v : Fin n}
    {st₀ st₁ : State} {acts : List (LocalAction n Msg IntAct)}
    (hrun : LocalRun alg v st₀ acts st₁) {a : LocalAction n Msg IntAct} (ha : a ∈ acts) :
    ∃ s s', alg.step v s a s' := by
  induction hrun with
  | nil _ => cases ha
  | cons hstep _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, _, hstep⟩
    · exact ih ha'

theorem mem_nodeProj_of_mem {n : Nat} {Msg IntAct : Type}
    {w : List (NetEvent n Msg IntAct)} {e : NetEvent n Msg IntAct} (he : e ∈ w) :
    e.action ∈ nodeProj e.node w := by
  unfold nodeProj
  exact List.mem_filterMap.mpr ⟨e, he, by simp⟩

/-! ## Explicit FIFO Channel Matching & Complete Untimed Words -/

/-- Explicit send-receive pairing certificate for a finite global event word `w`:
`pairs` is a bijection between all sends and all receives in `w` with matching channels
and payloads, send strictly before receive, and FIFO order per directed channel. -/
structure FIFOMatching {n : Nat} {Msg IntAct : Type}
    (w : List (NetEvent n Msg IntAct))
    (pairs : List (Fin w.length × Fin w.length)) : Prop where
  valid : ∀ p ∈ pairs,
    p.1.val < p.2.val ∧
    ∃ msg : Msg,
      w[p.1].action = .send w[p.2].node msg ∧
      w[p.2].action = .recv w[p.1].node msg
  nodup_send : (pairs.map Prod.fst).Nodup
  nodup_recv : (pairs.map Prod.snd).Nodup
  complete_send : ∀ (s : Fin w.length) (dst : Fin n) (msg : Msg),
    w[s].action = .send dst msg → s ∈ pairs.map Prod.fst
  complete_recv : ∀ (r : Fin w.length) (src : Fin n) (msg : Msg),
    w[r].action = .recv src msg → r ∈ pairs.map Prod.snd
  fifo : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs,
    w[p₁.1].node = w[p₂.1].node →
    w[p₁.2].node = w[p₂.2].node →
    p₁.1.val < p₂.1.val → p₁.2.val < p₂.2.val

/-- An untimed global event word `w` is legal and complete for `alg` if every node
projection is terminal/legal and all channel sends and receives have a complete FIFO matching. -/
def IsLegalComplete {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct)
    (w : List (NetEvent n Msg IntAct)) : Prop :=
  (∀ v : Fin n, LocalComplete alg v (nodeProj v w)) ∧
  ∃ pairs, FIFOMatching w pairs

/-! ## Supporting List, Permutation, and Projection Lemmas -/

private theorem pairwise_idxOf_lt {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) :
    l.Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj order
  simpa only [hnd.idxOf_getElem i hi, hnd.idxOf_getElem j hj] using order

private theorem pairwise_lt_finRange (m : Nat) :
    (List.finRange m).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

theorem map_finRange_getElem {α : Type} (l : List α) :
    (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem nodeProj_map {n : Nat} {Msg IntAct α : Type} (v : Fin n)
    (f : α → NetEvent n Msg IntAct) (l : List α) :
    nodeProj v (l.map f) =
      (l.filter fun a => decide ((f a).node = v)).map (fun a => (f a).action) := by
  unfold nodeProj
  rw [List.filterMap_map, ← List.filterMap_eq_map', List.filterMap_filter]
  simp only [Function.comp_apply, decide_eq_true_eq]

/-- Any permutation of `List.finRange m` preserving per-node local order yields the exact
same local projection at every node `v`. -/
theorem nodeProj_map_eq_of_preserves_local {n m : Nat} {Msg IntAct : Type}
    (ev : Fin m → NetEvent n Msg IntAct) {perm : List (Fin m)}
    (hperm : perm.Perm (List.finRange m))
    (hloc : ∀ i j : Fin m, i.val < j.val → (ev i).node = (ev j).node →
      perm.idxOf i < perm.idxOf j)
    (v : Fin n) :
    nodeProj v (perm.map ev) = nodeProj v ((List.finRange m).map ev) := by
  rw [nodeProj_map, nodeProj_map]
  let p : Fin m → Bool := fun i => decide ((ev i).node = v)
  have hnd : perm.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange m)
  have hpw : perm.Pairwise (fun x y => p x = true → p y = true → x < y) := by
    refine (pairwise_idxOf_lt hnd).imp fun {x y} hxy px py => ?_
    have hx : (ev x).node = v := of_decide_eq_true px
    have hy : (ev y).node = v := of_decide_eq_true py
    rcases lt_or_gt_of_ne (fun h : x = y => by subst y; exact Nat.lt_irrefl _ hxy) with hlt | hgt
    · exact hlt
    · have hbad := hloc y x hgt (hy.trans hx.symm)
      omega
  have hfilt : perm.filter p = (List.finRange m).filter p :=
    (hperm.filter p).eq_of_pairwise' (List.pairwise_filter.mpr hpw)
      ((pairwise_lt_finRange m).filter p)
  exact congrArg (List.map fun a => (ev a).action) hfilt

/-- Position of original event index `i : Fin m` inside the reordered mapped word `perm.map f`. -/
def mapPosOf {α : Type} {m : Nat} (f : Fin m → α) {perm : List (Fin m)}
    (hperm : perm.Perm (List.finRange m)) (i : Fin m) : Fin (perm.map f).length :=
  ⟨perm.idxOf i, by
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem (hperm.symm.subset (List.mem_finRange i))⟩

private theorem getElem_mapPosOf {α : Type} {m : Nat} (f : Fin m → α) {perm : List (Fin m)}
    (hperm : perm.Perm (List.finRange m)) (i : Fin m) :
    (perm.map f)[mapPosOf f hperm i] = f i := by
  have hi := List.idxOf_lt_length_of_mem (hperm.symm.subset (List.mem_finRange i))
  change (perm.map f)[perm.idxOf i]'(by simpa only [List.length_map] using hi) = f i
  rw [List.getElem_map, List.getElem_idxOf]

private theorem mapPosOf_injective {α : Type} {m : Nat} (f : Fin m → α) {perm : List (Fin m)}
    (hperm : perm.Perm (List.finRange m)) :
    Function.Injective (mapPosOf f hperm) := by
  intro i j hij
  have hval : perm.idxOf i = perm.idxOf j := congrArg Fin.val hij
  have hi := List.idxOf_lt_length_of_mem (hperm.symm.subset (List.mem_finRange i))
  have hj := List.idxOf_lt_length_of_mem (hperm.symm.subset (List.mem_finRange j))
  calc i = perm[perm.idxOf i] := (List.getElem_idxOf hi).symm
    _ = perm[perm.idxOf j] := by congr
    _ = j := List.getElem_idxOf hj

private theorem mapPosOf_surjective {α : Type} {m : Nat} (f : Fin m → α) {perm : List (Fin m)}
    (hperm : perm.Perm (List.finRange m)) :
    Function.Surjective (mapPosOf f hperm) := by
  intro j
  have hj : j.val < perm.length := by simpa [List.length_map] using j.isLt
  refine ⟨perm[j.val]'hj, Fin.ext ?_⟩
  exact (hperm.nodup_iff.mpr (List.nodup_finRange m)).idxOf_getElem j.val hj

/-- Any causal permutation of a FIFO-matched word retains a complete FIFO matching with
the exact same send-receive pairs relocated via `mapPosOf`. -/
theorem fifoMatching_causal_reordering {n : Nat} {Msg IntAct : Type}
    {w : List (NetEvent n Msg IntAct)}
    {pairs : List (Fin w.length × Fin w.length)}
    (hfifo : FIFOMatching w pairs)
    (perm : List (Fin w.length))
    (hperm : perm.Perm (List.finRange w.length))
    (hloc : ∀ i j : Fin w.length, i.val < j.val → w[i].node = w[j].node →
      perm.idxOf i < perm.idxOf j)
    (hmsg : ∀ i j : Fin w.length, (i, j) ∈ pairs → perm.idxOf i < perm.idxOf j) :
    let ev : Fin w.length → NetEvent n Msg IntAct := fun i => w[i]
    let pos := mapPosOf ev hperm
    FIFOMatching (perm.map ev) (pairs.map fun p => (pos p.1, pos p.2)) := by
  intro ev pos
  refine
    { valid := ?_
      nodup_send := ?_
      nodup_recv := ?_
      complete_send := ?_
      complete_recv := ?_
      fifo := ?_ }
  · intro p hp
    rcases List.mem_map.mp hp with ⟨⟨s, r⟩, hsr, rfl⟩
    obtain ⟨_, msg, hs, hr⟩ := hfifo.valid (s, r) hsr
    refine ⟨hmsg s r hsr, msg, ?_, ?_⟩
    · rw [getElem_mapPosOf, getElem_mapPosOf]; exact hs
    · rw [getElem_mapPosOf, getElem_mapPosOf]; exact hr
  · have hmap : (pairs.map fun p => (pos p.1, pos p.2)).map Prod.fst =
        (pairs.map Prod.fst).map pos := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact hfifo.nodup_send.map (mapPosOf_injective ev hperm)
  · have hmap : (pairs.map fun p => (pos p.1, pos p.2)).map Prod.snd =
        (pairs.map Prod.snd).map pos := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact hfifo.nodup_recv.map (mapPosOf_injective ev hperm)
  · intro s' dst msg hs'
    obtain ⟨s, rfl⟩ := mapPosOf_surjective ev hperm s'
    rw [getElem_mapPosOf] at hs'
    have hmem : s ∈ pairs.map Prod.fst := hfifo.complete_send s dst msg hs'
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    exact List.mem_map.mpr ⟨(pos p.1, pos p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  · intro r' src msg hr'
    obtain ⟨r, rfl⟩ := mapPosOf_surjective ev hperm r'
    rw [getElem_mapPosOf] at hr'
    have hmem : r ∈ pairs.map Prod.snd := hfifo.complete_recv r src msg hr'
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    exact List.mem_map.mpr ⟨(pos p.1, pos p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  · intro p₁' hp₁' p₂' hp₂' hsrc hdst hlt
    rcases List.mem_map.mp hp₁' with ⟨⟨s₁, r₁⟩, h₁, rfl⟩
    rcases List.mem_map.mp hp₂' with ⟨⟨s₂, r₂⟩, h₂, rfl⟩
    rw [getElem_mapPosOf, getElem_mapPosOf] at hsrc hdst
    change perm.idxOf s₁ < perm.idxOf s₂ at hlt
    have hs_lt : s₁.val < s₂.val := by
      by_cases hgt : s₂.val < s₁.val
      · have hbad := hloc s₂ s₁ hgt hsrc.symm
        omega
      · by_cases heq : s₁.val = s₂.val
        · have : s₁ = s₂ := Fin.ext heq
          subst this
          omega
        · omega
    have hr_lt : r₁.val < r₂.val := hfifo.fifo (s₁, r₁) h₁ (s₂, r₂) h₂ hsrc hdst hs_lt
    exact hloc r₁ r₂ hr_lt hdst

theorem hasSessions_map {n : Nat} {A B : Type} (f : A → B)
    (loc : B → Fin n) (isSpecial : B → Bool) (s : Nat) (l : List A) :
    HasSessions loc isSpecial s (l.map f) ↔
      HasSessions (fun a => loc (f a)) (fun a => isSpecial (f a)) s l := by
  induction s generalizing l with
  | zero => simp [HasSessions]
  | succ s ih =>
    constructor
    · rintro ⟨pre, suf, heq, hpre, hsuf⟩
      obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp heq
      refine ⟨l₁, l₂, rfl, fun v => ?_, (ih l₂).mp hsuf⟩
      obtain ⟨b, hb, hsp, hloc⟩ := hpre v
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ⟨a, ha, hsp, hloc⟩
    · rintro ⟨pre, suf, rfl, hpre, hsuf⟩
      refine ⟨pre.map f, suf.map f, List.map_append, fun v => ?_, (ih suf).mpr hsuf⟩
      obtain ⟨a, ha, hsp, hloc⟩ := hpre v
      exact ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩, hsp, hloc⟩

/-! ## Explicit Timing Semantics, Zero-Delay Retiming, and §16.6 Lower Bound Bridge -/

/-- A legal complete bounded-delay execution of `alg` with message delays in `[0, d]`
and a globally monotone clock allowing ordered simultaneous events. -/
structure TimedBoundedExec {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (d : ℝ≥0) where
  word : List (NetEvent n Msg IntAct)
  pairs : List (Fin word.length × Fin word.length)
  time : Fin word.length → ℝ≥0
  local_complete : ∀ v : Fin n, LocalComplete alg v (nodeProj v word)
  fifo : FIFOMatching word pairs
  clock_mono : ∀ i j : Fin word.length, i.val ≤ j.val → time i ≤ time j
  delay_le : ∀ p ∈ pairs, time p.2 ≤ time p.1 + d

/-- Any untimed legal complete word admits a zero-delay bounded-delay execution
(every event timestamped `0`, so every delivery delay is `0 ≤ d`). -/
def zeroDelayRetiming {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (d : ℝ≥0)
    (w : List (NetEvent n Msg IntAct))
    (hloc : ∀ v : Fin n, LocalComplete alg v (nodeProj v w))
    (pairs : List (Fin w.length × Fin w.length))
    (hfifo : FIFOMatching w pairs) : TimedBoundedExec alg d where
  word := w
  pairs := pairs
  time _ := 0
  local_complete := hloc
  fifo := hfifo
  clock_mono _ _ _ := le_rfl
  delay_le _ _ := zero_le

/-- Every causal permutation of a legal complete execution yields a legal complete
bounded-delay execution via identical node projections, relocated FIFO matching, and
zero-delay retiming. -/
def TimedBoundedExec.reorderedZeroDelay {n : Nat} {edge : Fin n → Fin n → Bool}
    {State Msg IntAct : Type} {alg : LocalAlgorithm n edge State Msg IntAct} {d : ℝ≥0}
    (T : TimedBoundedExec alg d) (perm : List (Fin T.word.length))
    (hperm : perm.Perm (List.finRange T.word.length))
    (hloc : ∀ i j : Fin T.word.length, i.val < j.val → T.word[i].node = T.word[j].node →
      perm.idxOf i < perm.idxOf j)
    (hmsg : ∀ i j : Fin T.word.length, (i, j) ∈ T.pairs → perm.idxOf i < perm.idxOf j) :
    TimedBoundedExec alg d :=
  let ev : Fin T.word.length → NetEvent n Msg IntAct := fun i => T.word[i]
  zeroDelayRetiming alg d (perm.map ev)
    (fun v => by
      have hproj := nodeProj_map_eq_of_preserves_local ev hperm hloc v
      rw [map_finRange_getElem T.word] at hproj
      rw [hproj]
      exact T.local_complete v)
    (T.pairs.map fun p => (mapPosOf ev hperm p.1, mapPosOf ev hperm p.2))
    (fifoMatching_causal_reordering T.fifo perm hperm hloc hmsg)

/-- Untimed specification: `alg` solves the `s`-session problem on every legal complete word. -/
def SolvesSessionsUntimed {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (s : Nat) : Prop :=
  ∀ w : List (NetEvent n Msg IntAct), IsLegalComplete alg w →
    HasSessions NetEvent.node NetEvent.isSpecial s w

/-- Timed bounded-delay specification: `alg` solves the `s`-session problem on every legal
complete execution with message delays in `[0, d]`. -/
def SolvesSessionsTimed {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (d : ℝ≥0) (s : Nat) : Prop :=
  ∀ T : TimedBoundedExec alg d,
    HasSessions NetEvent.node NetEvent.isSpecial s T.word

/-- Explicit equivalence between timed `[0, d]` solving and untimed solving via zero-delay
retiming. -/
theorem solvesSessionsTimed_iff_untimed {n : Nat} {edge : Fin n → Fin n → Bool}
    {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (d : ℝ≥0) (s : Nat) :
    SolvesSessionsTimed alg d s ↔ SolvesSessionsUntimed alg s := by
  constructor
  · intro h w ⟨hloc, pairs, hfifo⟩
    exact h (zeroDelayRetiming alg d w hloc pairs hfifo)
  · intro h T
    exact h T.word ⟨T.local_complete, T.pairs, T.fifo⟩

/-- Admissibility hypothesis: a reference legal complete run in which every matched message
delivery takes exact time `d`. Makes NO assumption of `HasSessions`. -/
structure ExactDelayRun {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (alg : LocalAlgorithm n edge State Msg IntAct) (d : ℝ≥0)
    extends TimedBoundedExec alg d where
  exact_delay : ∀ p ∈ pairs, time p.2 = time p.1 + d

/-- Derive the existing `AsyncTimedExec edge d` from an `ExactDelayRun` in original
`List.finRange` event order. -/
def ExactDelayRun.toAsyncTimedExec {n : Nat} {edge : Fin n → Fin n → Bool}
    {State Msg IntAct : Type} {alg : LocalAlgorithm n edge State Msg IntAct} {d : ℝ≥0}
    (R : ExactDelayRun alg d) : AsyncTimedExec edge d where
  m := R.word.length
  loc i := R.word[i].node
  isSpecial i := R.word[i].isSpecial
  time := R.time
  msgEdge i j := (i, j) ∈ R.pairs
  msg_graph i j hij := by
    obtain ⟨_, msg, hs, _⟩ := R.fifo.valid (i, j) hij
    obtain ⟨st, hrun, _⟩ := R.local_complete R.word[i].node
    have hmem : LocalAction.send R.word[j].node msg ∈ nodeProj R.word[i].node R.word :=
      hs ▸ mem_nodeProj_of_mem (List.getElem_mem i.isLt)
    obtain ⟨s, s', hstep⟩ := localRun_mem_step hrun hmem
    exact alg.send_edge _ s _ msg s' hstep
  msg_order i j hij := (R.fifo.valid (i, j) hij).1
  local_time i j hlt _ := R.clock_mono i j (Nat.le_of_lt hlt)
  msg_delay i j hij := (R.exact_delay (i, j) hij).ge

/-- **§16.6 Protocol Bridge to Theorem 16.9 (`afl83_special_event_lower_bound`)**:
If a clock-free FIFO local algorithm `alg` solves the `s`-session problem over all legal
complete `[0, d]`-delay executions, then every admissible exact-`d` reference run `R` must
contain a special action at timestamp at least `(s - 1) * D * d`. -/
theorem afl83_protocol_s_session_lower_bound
    {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    {d : ℝ≥0} (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (alg : LocalAlgorithm n edge State Msg IntAct)
    (hSolves : SolvesSessionsTimed alg d s)
    (R : ExactDelayRun alg d) :
    ∃ i : Fin R.word.length, R.word[i].isSpecial = true ∧ ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ R.time i := by
  apply afl83_special_event_lower_bound hSymm u0 v0 D hD hDist hd s hs R.toAsyncTimedExec
  intro perm hReord
  let hTimed : TimedBoundedExec alg d :=
    R.toTimedBoundedExec.reorderedZeroDelay perm hReord.is_perm
      hReord.preserves_local hReord.preserves_msg
  have hSess : HasSessions NetEvent.node NetEvent.isSpecial s hTimed.word :=
    hSolves hTimed
  change HasSessions NetEvent.node NetEvent.isSpecial s (perm.map (fun i => R.word[i])) at hSess
  exact (hasSessions_map (fun i : Fin R.word.length => R.word[i])
    NetEvent.node NetEvent.isSpecial s perm).mp hSess

/-- Equivalent form quantified over all untimed legal complete words. -/
theorem afl83_protocol_s_session_lower_bound_of_untimed
    {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    {d : ℝ≥0} (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (alg : LocalAlgorithm n edge State Msg IntAct)
    (hSolves : SolvesSessionsUntimed alg s)
    (R : ExactDelayRun alg d) :
    ∃ i : Fin R.word.length, R.word[i].isSpecial = true ∧ ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ R.time i :=
  afl83_protocol_s_session_lower_bound hSymm u0 v0 D hD hDist hd s hs alg
    ((solvesSessionsTimed_iff_untimed alg d s).mpr hSolves) R

end DistributedAlgorithms.Synchronizers.SessionProtocolBound
