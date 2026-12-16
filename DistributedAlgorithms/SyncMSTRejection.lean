import DistributedAlgorithms.SyncMSTTermination

/-!
# Synchronous MST Persistent-Rejection Search (`O(|E| + n log n)` Messages)

Formalizes the synchronous MST message reduction from Section 4.4 on a reliable
simple undirected network `G : SimpleGraph (Fin n)` with symmetric edge mask
`edgeMask G` and local incident weights `fun u => w s(v, u)`.

During each search phase, old fragment labels remain fixed while each vertex
tests its remaining unrejected incident ports in increasing weight order using
two synchronous rounds per probe opportunity (request in even rounds `2 * k`,
reply in odd rounds `2 * k + 1`). Every delivered request is answered along the
reverse edge regardless of whether the responder has already finished its own
search, and simultaneous opposite requests are legal. Accepted crossing edges
suppress all further outgoing probes for the phase, while same-fragment
rejections are recorded persistently in a directed local table across phases.

Main results:
- `phase_local_minimum`: under a sound rejection record and distinct edge
  weights, the post-search local best candidate at every vertex equals the
  round-1 local best candidate of `SyncMSTMinimum.runPhase` (with distinct-free
  soundness, completeness, and minimality proved alongside).
- `phases_message_bound`: starting from an empty rejection record, the total
  actual occupied request/reply slots over `phases` search phases is at most
  `2 * (directedEdgeCount G + phases * n)`.
- `reportMessages_eq`: the continuation starts from the post-search candidates
  and sends one upward report per nonroot, with no all-edges label exchange.
- `syncMST_rejection_log2_succ`: the actual probe, report, notification and reroot
  phases halt locally with an MST after at most `Nat.log2 n + 1` phases, each
  taking at most `5 * n` rounds. Rejected directed ports are charged once across
  the entire run. `probeRun_frozen` gives silence after halting.
-/

namespace DistributedAlgorithms.SyncMSTRejection

open SyncMSTMinimum
open SyncMSTJoin
open SyncMSTReroot
open SyncMSTIteration
open SyncMSTTermination

variable {W : Type} [LinearOrder W]

/-! ## Local Weight-Sorted Port Order -/

/-- Local total preorder on candidate ports ordered by incident weight, breaking
ties by vertex index. -/
def portLe {n : Nat} (iw : Fin n → W) (a b : Fin n) : Bool :=
  if iw a < iw b then true
  else if iw a = iw b then decide (a.val ≤ b.val)
  else false

theorem portLe_total {n : Nat} (iw : Fin n → W) (a b : Fin n) :
    portLe iw a b = true ∨ portLe iw b a = true := by
  unfold portLe
  rcases lt_trichotomy (iw a) (iw b) with hlt | heq | hgt
  · left
    rw [ite_eq_left hlt]
  · rw [heq]
    have hnot : ¬ iw b < iw b := lt_irrefl _
    by_cases hval : a.val ≤ b.val
    · left
      rw [ite_eq_right hnot, ite_eq_left rfl, decide_eq_true hval]
    · right
      have hba : b.val ≤ a.val := by omega
      rw [ite_eq_right hnot, ite_eq_left rfl, decide_eq_true hba]
  · right
    rw [ite_eq_left hgt]

theorem portLe_trans {n : Nat} (iw : Fin n → W) {a b c : Fin n}
    (hab : portLe iw a b = true) (hbc : portLe iw b c = true) :
    portLe iw a c = true := by
  unfold portLe at hab hbc ⊢
  by_cases h1 : iw a < iw b
  · by_cases h2 : iw b < iw c
    · rw [ite_eq_left (lt_trans h1 h2)]
    · rw [ite_eq_right h2] at hbc
      by_cases h2eq : iw b = iw c
      · rw [ite_eq_left (h2eq ▸ h1)]
      · rw [ite_eq_right h2eq] at hbc
        cases hbc
  · rw [ite_eq_right h1] at hab
    by_cases h1eq : iw a = iw b
    · rw [ite_eq_left h1eq, decide_eq_true_eq] at hab
      by_cases h2 : iw b < iw c
      · rw [ite_eq_left (h1eq.symm ▸ h2)]
      · rw [ite_eq_right h2] at hbc
        by_cases h2eq : iw b = iw c
        · rw [ite_eq_left h2eq, decide_eq_true_eq] at hbc
          have h3eq : iw a = iw c := h1eq.trans h2eq
          have hnotlt : ¬ iw a < iw c := by rw [h3eq]; exact lt_irrefl _
          rw [ite_eq_right hnotlt, ite_eq_left h3eq, decide_eq_true_eq]
          exact le_trans hab hbc
        · rw [ite_eq_right h2eq] at hbc
          cases hbc
    · rw [ite_eq_right h1eq] at hab
      cases hab

theorem portLe_weight_le {n : Nat} (iw : Fin n → W) {a b : Fin n}
    (h : portLe iw a b = true) : iw a ≤ iw b := by
  unfold portLe at h
  by_cases hlt : iw a < iw b
  · exact le_of_lt hlt
  · rw [ite_eq_right hlt] at h
    by_cases heq : iw a = iw b
    · exact le_of_eq heq
    · rw [ite_eq_right heq] at h
      cases h

/-- Static local port list containing every vertex in `Fin n` exactly once,
ordered by nondecreasing local incident weight. -/
def localPorts {n : Nat} (iw : Fin n → W) : List (Fin n) :=
  (List.finRange n).insertionSort (fun a b => portLe iw a b = true)

/-- Safe positional lookup into a port list. -/
def nthPort {n : Nat} : List (Fin n) → Nat → Option (Fin n)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthPort xs k

theorem localPorts_length {n : Nat} (iw : Fin n → W) : (localPorts iw).length = n := by
  simp [localPorts, List.length_insertionSort]

theorem mem_localPorts {n : Nat} (iw : Fin n → W) (u : Fin n) : u ∈ localPorts iw :=
  (List.mem_insertionSort _).mpr (List.mem_finRange u)

theorem pairwise_localPorts {n : Nat} (iw : Fin n → W) :
    (localPorts iw).Pairwise (fun a b => portLe iw a b = true) := by
  let _ : Std.Total (fun a b => portLe iw a b = true) := ⟨portLe_total iw⟩
  let _ : IsTrans (Fin n) (fun a b => portLe iw a b = true) :=
    ⟨fun _ _ _ hab hbc => portLe_trans iw hab hbc⟩
  exact List.pairwise_insertionSort _ (List.finRange n)

private theorem nthPort_eq_none_of_ge {n : Nat} : ∀ (xs : List (Fin n)) {k : Nat},
    xs.length ≤ k → nthPort xs k = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, k + 1, h => nthPort_eq_none_of_ge xs (Nat.le_of_succ_le_succ h)

private theorem nthPort_mem {n : Nat} : ∀ {xs : List (Fin n)} {k : Nat} {u : Fin n},
    nthPort xs k = some u → u ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, u, h => by
    have hxu : x = u := Option.some.inj h
    subst hxu
    exact List.mem_cons.mpr (Or.inl rfl)
  | _ :: xs, k + 1, u, h =>
    List.mem_cons.mpr (Or.inr (nthPort_mem h))

private theorem exists_nthPort_of_mem {n : Nat} : ∀ {xs : List (Fin n)} {u : Fin n},
    u ∈ xs → ∃ k < xs.length, nthPort xs k = some u
  | [], _, h => by cases h
  | x :: xs, u, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨k, hk, hnth⟩ := exists_nthPort_of_mem hmem
      exact ⟨k + 1, Nat.succ_lt_succ hk, hnth⟩

private theorem nthPort_pairwise_of_lt {n : Nat} {R : Fin n → Fin n → Prop} :
    ∀ {xs : List (Fin n)}, xs.Pairwise R →
    ∀ {i j : Nat} {a b : Fin n}, i < j →
      nthPort xs i = some a → nthPort xs j = some b → R a b
  | [], _, _, _, _, _, _, hi, _ => by cases hi
  | _ :: _, _, 0, 0, _, _, hij, _, _ => by omega
  | x :: xs, hpw, 0, j + 1, a, b, _, hi, hj => by
    obtain ⟨hx_all, _⟩ := List.pairwise_cons.mp hpw
    have hxa : x = a := Option.some.inj hi
    subst hxa
    exact hx_all b (nthPort_mem hj)
  | _ :: _, _, i + 1, 0, _, _, hij, _, _ => by omega
  | _ :: xs, hpw, i + 1, j + 1, a, b, hij, hi, hj => by
    obtain ⟨_, hxs_pw⟩ := List.pairwise_cons.mp hpw
    exact nthPort_pairwise_of_lt hxs_pw (Nat.lt_of_succ_lt_succ hij) hi hj

/-! ## Rejection Record Predicates and Coarsening -/

/-- Initial empty directed rejection record before the first search phase. -/
def emptyRejected (n : Nat) : Fin n → Fin n → Bool :=
  fun _ _ => false

/-- Label coarsening: every pair in the same old fragment remains in the same new fragment. -/
def Coarsens {n : Nat} (l₁ l₂ : Fin n → Fin n) : Prop :=
  ∀ u v : Fin n, l₁ u = l₁ v → l₂ u = l₂ v

/-- A directed rejection table is sound for `(G, label)` when every recorded rejection
`(v, u)` is a physical edge whose endpoints belong to the same fragment. -/
def SoundRejected {n : Nat} (G : SimpleGraph (Fin n)) (label : Fin n → Fin n)
    (rej : Fin n → Fin n → Bool) : Prop :=
  ∀ v u : Fin n, rej v u = true → G.Adj v u ∧ label u = label v

theorem soundRejected_empty {n : Nat} (G : SimpleGraph (Fin n)) (label : Fin n → Fin n) :
    SoundRejected G label (emptyRejected n) := by
  intro _ _ h
  cases h

theorem soundRejected_coarsen {n : Nat} {G : SimpleGraph (Fin n)}
    {l₁ l₂ : Fin n → Fin n} {rej : Fin n → Fin n → Bool}
    (hSound : SoundRejected G l₁ rej) (hCoarse : Coarsens l₁ l₂) :
    SoundRejected G l₂ rej := by
  intro v u hrej
  obtain ⟨hadj, hlbl⟩ := hSound v u hrej
  exact ⟨hadj, hCoarse u v hlbl⟩

/-! ## Two-Round-Per-Probe Search Protocol -/

/-- Local reply produced by a probed neighbor comparing the requester's label to its own. -/
inductive Reply where
  | accept
  | reject
  deriving DecidableEq

/-- Messages of the two-round-per-probe rejection-based search protocol. -/
inductive SearchMsg (n : Nat) where
  | test (frag : Fin n)
  | reply (ans : Reply)
  deriving DecidableEq

/-- Local input for one search phase at a vertex. -/
structure SearchInput (n : Nat) (W : Type) where
  label : Fin n
  incidentWeight : Fin n → W
  rejected : Fin n → Bool

/-- Local process state during one search phase. -/
structure SearchState (n : Nat) (W : Type) where
  clock : Nat
  label : Fin n
  incidentWeight : Fin n → W
  ports : List (Fin n)
  rejected : Fin n → Bool
  accepted : Option (Candidate n W)
  pendingProbe : Option (Fin n)
  pendingReplies : Fin n → Option Reply

/-- Next candidate port probed by `v` at paired step `st.clock / 2`, if `v` has not
yet accepted a crossing edge and that slot is an adjacent, unrejected port. -/
def nextProbe {n : Nat} (edge : Fin n → Fin n → Bool)
    (v : Fin n) (st : SearchState n W) : Option (Fin n) :=
  if st.accepted.isNone = true then
    match nthPort st.ports (st.clock / 2) with
    | some u => if (edge v u && !st.rejected u) = true then some u else none
    | none => none
  else
    none

/-- Synchronous two-round-per-probe search protocol with persistent directed
rejection records.

- In even round `2 * k`, each node that has not yet accepted an external edge tests
  port `k` of its weight-sorted local port list if adjacent and unrejected, emitting
  `SearchMsg.test st.label`. Every node (even if already finished) queues a local
  `Reply.reject` / `Reply.accept` for every delivered `SearchMsg.test`.
- In odd round `2 * k + 1`, every node sends its queued `SearchMsg.reply` messages.
  Each requester consumes only the reply from its own `pendingProbe`: an `accept`
  records `accepted` and suppresses all further outgoing tests in the phase, while
  a `reject` persists in `rejected`. -/
def searchProtocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Synchronous.Protocol n (SearchInput n W) (SearchState n W) (SearchMsg n) where
  edge := edge
  init := fun _ inp =>
    { clock := 0
      label := inp.label
      incidentWeight := inp.incidentWeight
      ports := localPorts inp.incidentWeight
      rejected := inp.rejected
      accepted := none
      pendingProbe := none
      pendingReplies := fun _ => none }
  send := fun v st recipient =>
    if st.clock % 2 = 0 then
      match nextProbe edge v st with
      | some u => if u = recipient then some (SearchMsg.test st.label) else none
      | none => none
    else
      match st.pendingReplies recipient with
      | some ans => some (SearchMsg.reply ans)
      | none => none
  update := fun v st inbox =>
    if st.clock % 2 = 0 then
      { st with
        clock := st.clock + 1
        pendingProbe := nextProbe edge v st
        pendingReplies := fun u =>
          match inbox u with
          | some (SearchMsg.test lbl) =>
            some (if lbl = st.label then Reply.reject else Reply.accept)
          | _ => none }
    else
      let res :=
        match st.pendingProbe with
        | some u =>
          match inbox u with
          | some (SearchMsg.reply Reply.accept) =>
            (some ({ src := v, dst := u, weight := st.incidentWeight u } : Candidate n W),
              st.rejected)
          | some (SearchMsg.reply Reply.reject) =>
            (st.accepted, fun x => if x = u then true else st.rejected x)
          | _ => (st.accepted, st.rejected)
        | none => (st.accepted, st.rejected)
      { st with
        clock := st.clock + 1
        accepted := res.1
        rejected := res.2
        pendingProbe := none
        pendingReplies := fun _ => none }

/-- Local inputs for one search phase on forest `F` with edge weights `w` and
persistent rejection record `rej`. -/
def searchInput {n : Nat} (F : Forest n) (w : Sym2 (Fin n) → W)
    (rej : Fin n → Fin n → Bool) : Fin n → SearchInput n W :=
  fun v =>
    { label := F.label v
      incidentWeight := fun u => w s(v, u)
      rejected := rej v }

/-- Synchronous execution of the persistent-rejection search phase. -/
abbrev runSearch {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) (t : Nat) :
    Fin n → SearchState n W :=
  Synchronous.run (searchProtocol (edgeMask G)) (searchInput F w rej) t

/-- Number of synchronous rounds per search phase (`n` two-round probe opportunities). -/
def searchRounds (n : Nat) : Nat := 2 * n

/-- Local best crossing candidate discovered by vertex `v` at the end of a search phase. -/
def searchBest {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) (v : Fin n) :
    Option (Candidate n W) :=
  (runSearch G F w rej (searchRounds n) v).accepted

/-- Updated persistent directed rejection record after one search phase. -/
def searchRejected {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) :
    Fin n → Fin n → Bool :=
  fun v => (runSearch G F w rej (searchRounds n) v).rejected

/-- Actual occupied message slots of one search phase (`2 * n` synchronous rounds). -/
def searchMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) : Nat :=
  Synchronous.messages (searchProtocol (edgeMask G)) (searchInput F w rej) (searchRounds n)

/-! ## Execution Invariants and Two-Round Simulation -/

theorem runSearch_clock {n : Nat} (edge : Fin n → Fin n → Bool)
    (inp : Fin n → SearchInput n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (searchProtocol edge) inp t v).clock = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((searchProtocol edge).update v
      (Synchronous.run (searchProtocol edge) inp t v) _).clock = t + 1
    generalize (Synchronous.run (searchProtocol edge) inp t v) = st at ih ⊢
    dsimp only [searchProtocol]
    by_cases h : st.clock % 2 = 0
    · rw [ite_eq_left h]; exact congrArg (· + 1) ih
    · rw [ite_eq_right h]; exact congrArg (· + 1) ih

theorem runSearch_label {n : Nat} (edge : Fin n → Fin n → Bool)
    (inp : Fin n → SearchInput n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (searchProtocol edge) inp t v).label = (inp v).label := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((searchProtocol edge).update v
      (Synchronous.run (searchProtocol edge) inp t v) _).label = (inp v).label
    generalize (Synchronous.run (searchProtocol edge) inp t v) = st at ih ⊢
    dsimp only [searchProtocol]
    by_cases h : st.clock % 2 = 0
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h]; exact ih

theorem runSearch_incidentWeight {n : Nat} (edge : Fin n → Fin n → Bool)
    (inp : Fin n → SearchInput n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (searchProtocol edge) inp t v).incidentWeight = (inp v).incidentWeight := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((searchProtocol edge).update v
      (Synchronous.run (searchProtocol edge) inp t v) _).incidentWeight = (inp v).incidentWeight
    generalize (Synchronous.run (searchProtocol edge) inp t v) = st at ih ⊢
    dsimp only [searchProtocol]
    by_cases h : st.clock % 2 = 0
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h]; exact ih

theorem runSearch_ports {n : Nat} (edge : Fin n → Fin n → Bool)
    (inp : Fin n → SearchInput n W) (t : Nat) (v : Fin n) :
    (Synchronous.run (searchProtocol edge) inp t v).ports =
      localPorts (inp v).incidentWeight := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((searchProtocol edge).update v
      (Synchronous.run (searchProtocol edge) inp t v) _).ports =
      localPorts (inp v).incidentWeight
    generalize (Synchronous.run (searchProtocol edge) inp t v) = st at ih ⊢
    dsimp only [searchProtocol]
    by_cases h : st.clock % 2 = 0
    · rw [ite_eq_left h]; exact ih
    · rw [ite_eq_right h]; exact ih

theorem nextProbe_even_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (k : Nat) (v u : Fin n) :
    nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u ↔
      (runSearch G F w rej (2 * k) v).accepted = none ∧
      nthPort (localPorts (fun x => w s(v, x))) k = some u ∧
      G.Adj v u ∧
      (runSearch G F w rej (2 * k) v).rejected u = false := by
  have hclk : (runSearch G F w rej (2 * k) v).clock = 2 * k :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k) v
  have hports : (runSearch G F w rej (2 * k) v).ports = localPorts (fun x => w s(v, x)) :=
    runSearch_ports (edgeMask G) (searchInput F w rej) (2 * k) v
  unfold nextProbe
  rw [hclk, hports, show 2 * k / 2 = k by omega]
  cases hacc : (runSearch G F w rej (2 * k) v).accepted with
  | some _ =>
    simp
  | none =>
    simp only [Option.isNone, ite_true]
    cases hnth : nthPort (localPorts (fun x => w s(v, x))) k with
    | none =>
      simp
    | some u' =>
      dsimp only
      by_cases hadj : G.Adj v u'
      · by_cases hrej : (runSearch G F w rej (2 * k) v).rejected u' = false
        · have hcond :
              (edgeMask G v u' && !(runSearch G F w rej (2 * k) v).rejected u') = true := by
            simp [edgeMask, hadj, hrej]
          rw [ite_eq_left hcond]
          constructor
          · intro heq
            have hu : u' = u := Option.some.inj heq
            subst hu
            exact ⟨True.intro, rfl, hadj, hrej⟩
          · rintro ⟨_, heq, _, _⟩
            exact heq
        · have hcond :
              ¬ (edgeMask G v u' && !(runSearch G F w rej (2 * k) v).rejected u') = true := by
            cases hrv : (runSearch G F w rej (2 * k) v).rejected u'
            · exact False.elim (hrej hrv)
            · simp
          rw [ite_eq_right hcond]
          constructor
          · intro h; cases h
          · rintro ⟨_, heq, _, hrf⟩
            have hu : u' = u := Option.some.inj heq
            subst hu
            exact False.elim (hrej hrf)
      · have hcond :
            ¬ (edgeMask G v u' && !(runSearch G F w rej (2 * k) v).rejected u') = true := by
          simp [edgeMask, hadj]
        rw [ite_eq_right hcond]
        constructor
        · intro h; cases h
        · rintro ⟨_, heq, hadju, _⟩
          have hu : u' = u := Option.some.inj heq
          subst hu
          exact False.elim (hadj hadju)

/-- After `n` probe opportunities (`k ≥ n`), exhausted nodes emit no further probes. -/
theorem nextProbe_eq_none_of_ge {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    {k : Nat} (hk : n ≤ k) (v : Fin n) :
    nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = none := by
  cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
  | none => rfl
  | some u =>
    have hnth := ((nextProbe_even_iff k v u).mp hnp).2.1
    have hnone := nthPort_eq_none_of_ge (localPorts (fun x => w s(v, x)))
      (k := k) (by simpa only [localPorts_length] using hk)
    rw [hnone] at hnth
    cases hnth

/-- Even round `2 * k` delivers `SearchMsg.test (F.label v)` on `(v, u)` iff `v` probes `u`. -/
theorem delivery_even {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (v u : Fin n) :
    Synchronous.delivery (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k)) v u =
      if nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u then
        some (SearchMsg.test (F.label v))
      else
        none := by
  have hclk : (runSearch G F w rej (2 * k) v).clock = 2 * k :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k) v
  have hlbl : (runSearch G F w rej (2 * k) v).label = F.label v :=
    runSearch_label (edgeMask G) (searchInput F w rej) (2 * k) v
  unfold Synchronous.delivery
  dsimp only [searchProtocol]
  rw [hclk, hlbl, ite_eq_left (by omega : 2 * k % 2 = 0)]
  cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
  | none =>
    by_cases he : edgeMask G v u = true <;> simp [he]
  | some u' =>
    by_cases hu : u' = u
    · subst hu
      have hadj : G.Adj v u' := ((nextProbe_even_iff k v u').mp hnp).2.2.1
      simp [edgeMask, hadj]
    · simp [hu]

private theorem search_odd_state {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (v : Fin n) :
    (runSearch G F w rej (2 * k + 1) v).accepted = (runSearch G F w rej (2 * k) v).accepted ∧
    (runSearch G F w rej (2 * k + 1) v).rejected = (runSearch G F w rej (2 * k) v).rejected ∧
    (runSearch G F w rej (2 * k + 1) v).pendingProbe =
      nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) := by
  have hclk : (runSearch G F w rej (2 * k) v).clock = 2 * k :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k) v
  have hstep :
      runSearch G F w rej (2 * k + 1) v =
        (searchProtocol (edgeMask G)).update v (runSearch G F w rej (2 * k) v)
          (fun u => Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k)) u v) := rfl
  rw [hstep]
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_left (by omega : 2 * k % 2 = 0)]
  exact ⟨rfl, rfl, rfl⟩

private theorem pendingReplies_odd {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (u v : Fin n) :
    (runSearch G F w rej (2 * k + 1) u).pendingReplies v =
      if nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u then
        some (if F.label v = F.label u then Reply.reject else Reply.accept)
      else
        none := by
  have hclk : (runSearch G F w rej (2 * k) u).clock = 2 * k :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k) u
  have hlbl : (runSearch G F w rej (2 * k) u).label = F.label u :=
    runSearch_label (edgeMask G) (searchInput F w rej) (2 * k) u
  have hstep :
      runSearch G F w rej (2 * k + 1) u =
        (searchProtocol (edgeMask G)).update u (runSearch G F w rej (2 * k) u)
          (fun x => Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k)) x u) := rfl
  rw [hstep]
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_left (by omega : 2 * k % 2 = 0)]
  dsimp only
  change (match Synchronous.delivery (searchProtocol (edgeMask G))
      (runSearch G F w rej (2 * k)) v u with
    | some (SearchMsg.test lbl) =>
      some (if lbl = (runSearch G F w rej (2 * k) u).label then Reply.reject else Reply.accept)
    | _ => none) = _
  rw [hlbl, delivery_even]
  by_cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u
  · rw [ite_eq_left hnp, ite_eq_left hnp]
  · rw [ite_eq_right hnp, ite_eq_right hnp]

/-- Odd round `2 * k + 1` delivers the exact local reply along the reverse edge `(u, v)`
iff `v` probed `u` in round `2 * k` (proved via symmetry `G.adj_symm`). -/
theorem delivery_odd {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (u v : Fin n) :
    Synchronous.delivery (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k + 1)) u v =
      if nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u then
        some (SearchMsg.reply (if F.label v = F.label u then Reply.reject else Reply.accept))
      else
        none := by
  have hclk : (runSearch G F w rej (2 * k + 1) u).clock = 2 * k + 1 :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k + 1) u
  unfold Synchronous.delivery
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0), pendingReplies_odd]
  by_cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u
  · have hadj : G.Adj v u := ((nextProbe_even_iff k v u).mp hnp).2.2.1
    have hsymm : G.Adj u v := G.adj_symm hadj
    rw [ite_eq_left hnp, ite_eq_left hnp]
    simp [edgeMask, hsymm]
  · rw [ite_eq_right hnp, ite_eq_right hnp]
    by_cases he : edgeMask G u v = true <;> simp [he]

private theorem step_pair_none {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    {k : Nat} {v : Fin n}
    (hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = none) :
    (runSearch G F w rej (2 * (k + 1)) v).accepted = (runSearch G F w rej (2 * k) v).accepted ∧
    (runSearch G F w rej (2 * (k + 1)) v).rejected = (runSearch G F w rej (2 * k) v).rejected := by
  have hclk : (runSearch G F w rej (2 * k + 1) v).clock = 2 * k + 1 :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k + 1) v
  obtain ⟨hacc, hrej, hprobe⟩ := search_odd_state (G := G) F w rej k v
  have hstep :
      runSearch G F w rej (2 * (k + 1)) v =
        (searchProtocol (edgeMask G)).update v (runSearch G F w rej (2 * k + 1) v)
          (fun x => Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k + 1)) x v) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    rfl
  rw [hstep]
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0)]
  dsimp only
  rw [hprobe, hnp]
  dsimp only
  exact ⟨hacc, hrej⟩

private theorem step_pair_reject {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    {k : Nat} {v u : Fin n}
    (hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u)
    (hlbl : F.label v = F.label u) :
    (runSearch G F w rej (2 * (k + 1)) v).accepted = (runSearch G F w rej (2 * k) v).accepted ∧
    (runSearch G F w rej (2 * (k + 1)) v).rejected =
      fun x => if x = u then true else (runSearch G F w rej (2 * k) v).rejected x := by
  have hclk : (runSearch G F w rej (2 * k + 1) v).clock = 2 * k + 1 :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k + 1) v
  obtain ⟨hacc, hrej, hprobe⟩ := search_odd_state (G := G) F w rej k v
  have hstep :
      runSearch G F w rej (2 * (k + 1)) v =
        (searchProtocol (edgeMask G)).update v (runSearch G F w rej (2 * k + 1) v)
          (fun x => Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k + 1)) x v) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    rfl
  rw [hstep]
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0)]
  dsimp only
  rw [hprobe, hnp]
  dsimp only
  let st := runSearch G F w rej (2 * k + 1) v
  let reply := Synchronous.delivery (searchProtocol (edgeMask G))
    (runSearch G F w rej (2 * k + 1)) u v
  change (match reply with
    | some (SearchMsg.reply Reply.accept) =>
      (some (⟨v, u, st.incidentWeight u⟩ : Candidate n W), st.rejected)
    | some (SearchMsg.reply Reply.reject) =>
      (st.accepted, fun x => if x = u then true else st.rejected x)
    | _ => (st.accepted, st.rejected)).1 = _ ∧
    (match reply with
    | some (SearchMsg.reply Reply.accept) =>
      (some (⟨v, u, st.incidentWeight u⟩ : Candidate n W), st.rejected)
    | some (SearchMsg.reply Reply.reject) =>
      (st.accepted, fun x => if x = u then true else st.rejected x)
    | _ => (st.accepted, st.rejected)).2 = _
  dsimp only [reply]
  rw [delivery_odd F w rej k u v, ite_eq_left hnp, ite_eq_left hlbl]
  dsimp only
  exact ⟨hacc, congrArg (fun r x => if x = u then true else r x) hrej⟩

private theorem step_pair_accept {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    {k : Nat} {v u : Fin n}
    (hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u)
    (hlbl : F.label v ≠ F.label u) :
    (runSearch G F w rej (2 * (k + 1)) v).accepted =
      some { src := v, dst := u, weight := w s(v, u) } ∧
    (runSearch G F w rej (2 * (k + 1)) v).rejected =
      (runSearch G F w rej (2 * k) v).rejected := by
  have hclk : (runSearch G F w rej (2 * k + 1) v).clock = 2 * k + 1 :=
    runSearch_clock (edgeMask G) (searchInput F w rej) (2 * k + 1) v
  have hiw : (runSearch G F w rej (2 * k + 1) v).incidentWeight = fun x => w s(v, x) :=
    runSearch_incidentWeight (edgeMask G) (searchInput F w rej) (2 * k + 1) v
  obtain ⟨_, hrej, hprobe⟩ := search_odd_state (G := G) F w rej k v
  have hstep :
      runSearch G F w rej (2 * (k + 1)) v =
        (searchProtocol (edgeMask G)).update v (runSearch G F w rej (2 * k + 1) v)
          (fun x => Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k + 1)) x v) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    rfl
  rw [hstep]
  dsimp only [searchProtocol]
  rw [hclk, ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0)]
  dsimp only
  rw [hprobe, hnp]
  dsimp only
  let st := runSearch G F w rej (2 * k + 1) v
  let reply := Synchronous.delivery (searchProtocol (edgeMask G))
    (runSearch G F w rej (2 * k + 1)) u v
  change (match reply with
    | some (SearchMsg.reply Reply.accept) =>
      (some (⟨v, u, st.incidentWeight u⟩ : Candidate n W), st.rejected)
    | some (SearchMsg.reply Reply.reject) =>
      (st.accepted, fun x => if x = u then true else st.rejected x)
    | _ => (st.accepted, st.rejected)).1 = _ ∧
    (match reply with
    | some (SearchMsg.reply Reply.accept) =>
      (some (⟨v, u, st.incidentWeight u⟩ : Candidate n W), st.rejected)
    | some (SearchMsg.reply Reply.reject) =>
      (st.accepted, fun x => if x = u then true else st.rejected x)
    | _ => (st.accepted, st.rejected)).2 = _
  dsimp only [reply]
  rw [delivery_odd F w rej k u v, ite_eq_left hnp, ite_eq_right hlbl]
  dsimp only
  exact ⟨congrArg (fun iw => some (⟨v, u, iw u⟩ : Candidate n W)) hiw, hrej⟩

/-! ## Single-Phase Correctness (`phase_local_minimum`) -/

private structure SearchInv {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (v : Fin n) : Prop where
  rejMono : ∀ u, rej v u = true → (runSearch G F w rej (2 * k) v).rejected u = true
  rejSound : ∀ u, (runSearch G F w rej (2 * k) v).rejected u = true →
    G.Adj v u ∧ F.label u = F.label v
  nonePrefix : (runSearch G F w rej (2 * k) v).accepted = none →
    ∀ i u, i < k → nthPort (localPorts (fun x => w s(v, x))) i = some u →
      G.Adj v u → F.label u = F.label v
  someSpec : ∀ c, (runSearch G F w rej (2 * k) v).accepted = some c →
    c.src = v ∧ G.Adj v c.dst ∧ F.label c.dst ≠ F.label v ∧
    c.weight = w s(v, c.dst) ∧
    ∀ u, G.Adj v u → F.label u ≠ F.label v → c.weight ≤ w s(v, u)

private theorem searchInv_holds {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) (k : Nat) (v : Fin n) :
    SearchInv G F w rej k v := by
  induction k with
  | zero =>
    refine ⟨fun _ h => h, fun u hu => hRej v u hu, fun _ i _ hi => by omega, fun _ hc => by cases hc⟩
  | succ k ih =>
    cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
    | none =>
      obtain ⟨haccEq, hrejEq⟩ := step_pair_none F w rej hnp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u hu; rw [hrejEq]; exact ih.rejMono u hu
      · intro u hu; rw [hrejEq] at hu; exact ih.rejSound u hu
      · intro haccNext i u hik hnth hadj
        rw [haccEq] at haccNext
        by_cases hilt : i < k
        · exact ih.nonePrefix haccNext i u hilt hnth hadj
        · have heq : i = k := by omega
          subst i
          cases hru : (runSearch G F w rej (2 * k) v).rejected u with
          | true => exact (ih.rejSound u hru).2
          | false =>
            have hsome := (nextProbe_even_iff k v u).mpr ⟨haccNext, hnth, hadj, hru⟩
            rw [hnp] at hsome
            cases hsome
      · intro c hc; rw [haccEq] at hc; exact ih.someSpec c hc
    | some u =>
      obtain ⟨hacc0, hnthk, hadju, _⟩ := (nextProbe_even_iff k v u).mp hnp
      by_cases hlbl : F.label v = F.label u
      · obtain ⟨haccEq, hrejEq⟩ := step_pair_reject F w rej hnp hlbl
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [hrejEq]
          by_cases hxu : x = u
          · simp [hxu]
          · simp [hxu, ih.rejMono x hx]
        · intro x hx
          rw [hrejEq] at hx
          by_cases hxu : x = u
          · subst hxu; exact ⟨hadju, hlbl.symm⟩
          · simp [hxu] at hx; exact ih.rejSound x hx
        · intro haccNext i x hik hnth hadj
          rw [haccEq] at haccNext
          by_cases hilt : i < k
          · exact ih.nonePrefix haccNext i x hilt hnth hadj
          · have heq : i = k := by omega
            subst i
            have hxu : u = x := Option.some.inj (hnthk.symm.trans hnth)
            subst hxu
            exact hlbl.symm
        · intro c hc
          rw [haccEq, hacc0] at hc
          cases hc
      · obtain ⟨haccEq, hrejEq⟩ := step_pair_accept F w rej hnp hlbl
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx; rw [hrejEq]; exact ih.rejMono x hx
        · intro x hx; rw [hrejEq] at hx; exact ih.rejSound x hx
        · intro haccNext; rw [haccEq] at haccNext; cases haccNext
        · intro c hc
          rw [haccEq] at hc
          have hce : ({ src := v, dst := u, weight := w s(v, u) } : Candidate n W) = c :=
            Option.some.inj hc
          subst hce
          refine ⟨rfl, hadju, Ne.symm hlbl, rfl, ?_⟩
          intro x hadjx hlblx
          obtain ⟨j, _, hnthj⟩ :=
            exists_nthPort_of_mem (mem_localPorts (fun y => w s(v, y)) x)
          rcases lt_trichotomy j k with hjk | rfl | hkj
          · exact False.elim (hlblx (ih.nonePrefix hacc0 j x hjk hnthj hadjx))
          · have hux : u = x := Option.some.inj (hnthk.symm.trans hnthj)
            subst hux
            exact le_rfl
          · exact portLe_weight_le (fun y => w s(v, y))
              (nthPort_pairwise_of_lt (pairwise_localPorts (fun y => w s(v, y))) hkj hnthk hnthj)

theorem searchRejected_mono {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) {v u : Fin n} (h : rej v u = true) :
    searchRejected G F w rej v u = true :=
  (searchInv_holds hRej n v).rejMono u h

theorem searchRejected_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) :
    SoundRejected G F.label (searchRejected G F w rej) :=
  fun v u hu => (searchInv_holds hRej n v).rejSound u hu

theorem searchBest_none_iff {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) (v : Fin n) :
    searchBest G F w rej v = none ↔ ∀ u, G.Adj v u → F.label u = F.label v := by
  have hInv := searchInv_holds (w := w) hRej n v
  constructor
  · intro hnone u hadj
    obtain ⟨i, hi, hnth⟩ := exists_nthPort_of_mem (mem_localPorts (fun x => w s(v, x)) u)
    rw [localPorts_length] at hi
    exact hInv.nonePrefix hnone i u hi hnth hadj
  · intro hall
    cases hbest : searchBest G F w rej v with
    | none => rfl
    | some c =>
      obtain ⟨_, hadj, hlbl, _, _⟩ := hInv.someSpec c hbest
      exact False.elim (hlbl (hall c.dst hadj))

theorem searchBest_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) {v : Fin n} {c : Candidate n W}
    (hc : searchBest G F w rej v = some c) :
    c.src = v ∧ G.Adj c.src c.dst ∧ F.label c.dst ≠ F.label c.src ∧ c.weight = w s(c.src, c.dst) := by
  obtain ⟨hsrc, hadj, hlbl, hw, _⟩ := (searchInv_holds hRej n v).someSpec c hc
  subst hsrc
  exact ⟨rfl, hadj, hlbl, hw⟩

theorem searchBest_minimal {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {F : Forest n} {w : Sym2 (Fin n) → W} {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej) {v u : Fin n} {c : Candidate n W}
    (hc : searchBest G F w rej v = some c) (hvu : G.Adj v u) (hlbl : F.label u ≠ F.label v) :
    c.weight ≤ w s(v, u) :=
  ((searchInv_holds hRej n v).someSpec c hc).2.2.2.2 u hvu hlbl

/-- Main single-phase correctness theorem: under a sound rejection record and
distinct edge weights, the persistent-rejection search produces the exact same
local best crossing candidate as round 1 of `SyncMSTMinimum.runPhase`. -/
theorem phase_local_minimum {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} {w : Sym2 (Fin n) → W}
    {rej : Fin n → Fin n → Bool}
    (hRej : SoundRejected G F.label rej)
    (distinct : Set.InjOn w G.edgeSet)
    (v : Fin n) :
    searchBest G F w rej v = (SyncMSTMinimum.runPhase G D F w 1 v).best := by
  cases h1 : searchBest G F w rej v with
  | none =>
    symm
    exact (SyncMSTMinimum.round1_none_iff (D := D) w v).mpr
      ((searchBest_none_iff hRej v).mp h1)
  | some c₁ =>
    cases h2 : (SyncMSTMinimum.runPhase G D F w 1 v).best with
    | none =>
      have hall := (SyncMSTMinimum.round1_none_iff (D := D) w v).mp h2
      obtain ⟨hsrc, hadj, hlbl, _⟩ := searchBest_sound hRej h1
      subst hsrc
      exact False.elim (hlbl (hall c₁.dst hadj))
    | some c₂ =>
      obtain ⟨hsrc₁, hadj₁, hlbl₁, hw₁⟩ := searchBest_sound hRej h1
      obtain ⟨hsrc₂, hadj₂, hlbl₂, hw₂⟩ := SyncMSTMinimum.round1_sound w h2
      have hadj₁' : G.Adj v c₁.dst := hsrc₁ ▸ hadj₁
      have hadj₂' : G.Adj v c₂.dst := hsrc₂ ▸ hadj₂
      have hlbl₁' : F.label c₁.dst ≠ F.label v := hsrc₁ ▸ hlbl₁
      have hlbl₂' : F.label c₂.dst ≠ F.label v := hsrc₂ ▸ hlbl₂
      have hle₁ : w s(v, c₁.dst) ≤ w s(v, c₂.dst) := by
        have hle := searchBest_minimal hRej h1 hadj₂' hlbl₂'
        rwa [hw₁, hsrc₁] at hle
      have hle₂ : w s(v, c₂.dst) ≤ w s(v, c₁.dst) := by
        have hle := SyncMSTMinimum.round1_minimal w h2 hadj₁' hlbl₁'
        rwa [hw₂, hsrc₂] at hle
      have heqW : w s(v, c₁.dst) = w s(v, c₂.dst) := le_antisymm hle₁ hle₂
      have hsym : s(v, c₁.dst) = s(v, c₂.dst) :=
        distinct (G.mem_edgeSet.mpr hadj₁') (G.mem_edgeSet.mpr hadj₂') heqW
      have hdst : c₁.dst = c₂.dst := by
        rcases Sym2.eq_iff.mp hsym with ⟨_, hd⟩ | ⟨hvc₂, _⟩
        · exact hd
        · exact False.elim (G.ne_of_adj hadj₂' hvc₂)
      cases c₁
      cases c₂
      dsimp only at hsrc₁ hsrc₂ hdst hw₁ hw₂
      subst hsrc₁
      subst hsrc₂
      subst hdst
      rw [hw₁, hw₂]

/-! ## Accounting Potential and Multi-Phase Message Bound (`phases_message_bound`) -/

private theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private theorem occupied_directedPorts_eq_double_sum {n : Nat} (f : Fin n → Fin n → Bool) :
    Synchronous.occupied (directedPorts n) (fun uv => f uv.1 uv.2) =
      ((List.finRange n).map (fun u =>
        ((List.finRange n).map (fun v => if f u v then 1 else 0)).sum)).sum := by
  unfold directedPorts
  rw [occupied_flatMap]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext u
  rw [occupied_map, ← sum_map_ite_eq_occupied]

private theorem occupied_directedPorts_swap {n : Nat} (f : Fin n → Fin n → Bool) :
    Synchronous.occupied (directedPorts n) (fun uv => f uv.2 uv.1) =
      Synchronous.occupied (directedPorts n) (fun uv => f uv.1 uv.2) := by
  rw [occupied_directedPorts_eq_double_sum (fun u v => f v u),
      occupied_directedPorts_eq_double_sum f]
  exact list_sum_swap (List.finRange n) (List.finRange n) (fun u v => if f v u then 1 else 0)

private theorem occupied_set_true {α : Type} [DecidableEq α] {xs : List α}
    {r : α → Bool} {u : α}
    (hnd : xs.Nodup) (hmem : u ∈ xs) (hfalse : r u = false) :
    Synchronous.occupied xs (fun x => if x = u then true else r x) =
      Synchronous.occupied xs r + 1 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    obtain ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnd
    by_cases hxu : x = u
    · subst hxu
      have hcongr :
          Synchronous.occupied xs (fun y => if y = x then true else r y) =
            Synchronous.occupied xs r :=
        occupied_congr (fun y hy => by
          have hyx : y ≠ x := fun h => hxnot (h ▸ hy)
          simp [hyx])
      simp only [Synchronous.occupied] at hcongr ⊢
      simp only [List.filter_cons, hfalse, Bool.false_eq_true, ite_false, ite_true, List.length_cons, hcongr]
    · have hmem' : u ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (hxu rfl)
        · exact hmem'
      have hstep := ih hxs hmem'
      simp only [Synchronous.occupied] at hstep ⊢
      cases hrx : r x <;> simp only [List.filter_cons, ite_eq_right hxu, hrx, Bool.false_eq_true, ite_false, ite_true, List.length_cons, hstep]

private theorem occupied_le_of_imp {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = true → g x = true) :
    Synchronous.occupied xs f ≤ Synchronous.occupied xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [Synchronous.occupied] at hxs ⊢
    cases hf : f x with
    | false =>
      cases hg : g x <;> simp [hf, hg] <;> omega
    | true =>
      have hg : g x = true := h x (by simp) hf
      simp [hf, hg]
      omega

/-- Total number of directed entries marked `true` in a persistent rejection record. -/
def rejectedCount {n : Nat} (rej : Fin n → Fin n → Bool) : Nat :=
  Synchronous.occupied (directedPorts n) (fun uv => rej uv.1 uv.2)

/-- Number of vertices that have accepted a crossing edge in configuration `s`. -/
def acceptedCount {n : Nat} (s : Fin n → SearchState n W) : Nat :=
  Synchronous.occupied (List.finRange n) (fun v => (s v).accepted.isSome)

/-- Per-vertex accounting potential: recorded rejections plus acceptance indicator. -/
def localPotential {n : Nat} (st : SearchState n W) : Nat :=
  Synchronous.occupied (List.finRange n) st.rejected + if st.accepted.isSome then 1 else 0

/-- Global accounting potential: total recorded rejections plus filled acceptance slots. -/
def searchPotential {n : Nat} (s : Fin n → SearchState n W) : Nat :=
  rejectedCount (fun v => (s v).rejected) + acceptedCount s

theorem rejectedCount_empty (n : Nat) : rejectedCount (emptyRejected n) = 0 :=
  occupied_eq_zero (fun _ _ => rfl)

omit [LinearOrder W] in
theorem acceptedCount_le {n : Nat} (s : Fin n → SearchState n W) : acceptedCount s ≤ n := by
  unfold acceptedCount
  calc
    Synchronous.occupied (List.finRange n) (fun v => (s v).accepted.isSome)
        ≤ (List.finRange n).length := Synchronous.occupied_le _ _
    _ = n := by simp

theorem rejectedCount_le_directedEdgeCount {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {rej : Fin n → Fin n → Bool} (hAdj : ∀ v u, rej v u = true → G.Adj v u) :
    rejectedCount rej ≤ directedEdgeCount G := by
  unfold rejectedCount directedEdgeCount
  apply occupied_le_of_imp
  intro uv _ huv
  simp [edgeMask, hAdj uv.1 uv.2 huv]

omit [LinearOrder W] in
private theorem searchPotential_eq_sum {n : Nat} (s : Fin n → SearchState n W) :
    searchPotential s = ((List.finRange n).map (fun v => localPotential (s v))).sum := by
  unfold searchPotential rejectedCount acceptedCount localPotential directedPorts
  rw [occupied_flatMap, ← sum_map_ite_eq_occupied, ← list_sum_map_add]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext v
  rw [occupied_map]

/-- Odd round `2 * k + 1` occupies the exact same number of message slots as even round `2 * k`. -/
theorem roundMessages_odd_eq_even {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) (k : Nat) :
    Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k + 1)) =
      Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k)) := by
  unfold Synchronous.roundMessages
  change Synchronous.occupied (directedPorts n) _ = Synchronous.occupied (directedPorts n) _
  have hodd :
      Synchronous.occupied (directedPorts n)
        (fun uv => (Synchronous.delivery (searchProtocol (edgeMask G))
          (runSearch G F w rej (2 * k + 1)) uv.1 uv.2).isSome) =
      Synchronous.occupied (directedPorts n)
        (fun uv => decide (nextProbe (edgeMask G) uv.2 (runSearch G F w rej (2 * k) uv.2) = some uv.1)) := by
    apply occupied_congr
    intro uv _
    rw [delivery_odd]
    by_cases h : nextProbe (edgeMask G) uv.2 (runSearch G F w rej (2 * k) uv.2) = some uv.1
    · simp [h]
    · simp [h]
  have heven :
      Synchronous.occupied (directedPorts n)
        (fun uv => (Synchronous.delivery (searchProtocol (edgeMask G))
          (runSearch G F w rej (2 * k)) uv.1 uv.2).isSome) =
      Synchronous.occupied (directedPorts n)
        (fun uv => decide (nextProbe (edgeMask G) uv.1 (runSearch G F w rej (2 * k) uv.1) = some uv.2)) := by
    apply occupied_congr
    intro uv _
    rw [delivery_even]
    by_cases h : nextProbe (edgeMask G) uv.1 (runSearch G F w rej (2 * k) uv.1) = some uv.2
    · simp [h]
    · simp [h]
  rw [hodd, heven]
  exact occupied_directedPorts_swap (fun v u =>
    decide (nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) = some u))

private theorem roundMessages_even_eq_sum {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) (k : Nat) :
    Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k)) =
      ((List.finRange n).map (fun v =>
        if (nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v)).isSome then 1 else 0)).sum := by
  unfold Synchronous.roundMessages
  change Synchronous.occupied (directedPorts n) _ = _
  unfold directedPorts
  rw [occupied_flatMap]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext v
  rw [occupied_map]
  cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
  | none =>
    simp only [Option.isSome_none]
    exact occupied_eq_zero (fun u _ => by rw [delivery_even, hnp]; simp)
  | some u =>
    simp only [Option.isSome_some]
    have hcongr :
        Synchronous.occupied (List.finRange n)
          (fun x => (Synchronous.delivery (searchProtocol (edgeMask G))
            (runSearch G F w rej (2 * k)) v x).isSome) =
        Synchronous.occupied (List.finRange n) (fun x => decide (u = x)) := by
      apply occupied_congr
      intro x _
      rw [delivery_even, hnp]
      by_cases hux : u = x
      · subst hux; simp
      · simp [hux]
    rw [hcongr]
    exact occupied_eq_one_of_nodup (List.nodup_finRange n) (List.mem_finRange u)

private theorem localPotential_step_pair {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool)
    (k : Nat) (v : Fin n) :
    (if (nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v)).isSome then 1 else 0) +
      localPotential (runSearch G F w rej (2 * k) v) =
    localPotential (runSearch G F w rej (2 * (k + 1)) v) := by
  cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
  | none =>
    obtain ⟨haccEq, hrejEq⟩ := step_pair_none F w rej hnp
    unfold localPotential
    rw [haccEq, hrejEq]
    simp
  | some u =>
    obtain ⟨hacc0, _, _, hrejfalse⟩ := (nextProbe_even_iff k v u).mp hnp
    by_cases hlbl : F.label v = F.label u
    · obtain ⟨haccEq, hrejEq⟩ := step_pair_reject F w rej hnp hlbl
      unfold localPotential
      rw [haccEq, hrejEq]
      have hinc := occupied_set_true (List.nodup_finRange n) (List.mem_finRange u) hrejfalse
      rw [hinc]
      simp
      omega
    · obtain ⟨haccEq, hrejEq⟩ := step_pair_accept F w rej hnp hlbl
      unfold localPotential
      rw [haccEq, hrejEq, hacc0]
      simp
      omega

private theorem roundMessages_even_add_potential {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (F : Forest n) (w : Sym2 (Fin n) → W)
    (rej : Fin n → Fin n → Bool) (k : Nat) :
    Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * k)) +
      searchPotential (runSearch G F w rej (2 * k)) =
    searchPotential (runSearch G F w rej (2 * (k + 1))) := by
  rw [roundMessages_even_eq_sum, searchPotential_eq_sum, searchPotential_eq_sum, ← list_sum_map_add]
  apply congrArg List.sum
  apply congrArg (fun fn => (List.finRange n).map fn)
  funext v
  exact localPotential_step_pair F w rej k v

private theorem messages_two_mul_add_potential {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (F : Forest n) (w : Sym2 (Fin n) → W)
    (rej : Fin n → Fin n → Bool) (m : Nat) :
    Synchronous.messages (searchProtocol (edgeMask G)) (searchInput F w rej) (2 * m) +
      2 * searchPotential (runSearch G F w rej 0) =
    2 * searchPotential (runSearch G F w rej (2 * m)) := by
  induction m with
  | zero =>
    simp [Synchronous.messages]
  | succ m ih =>
    have hmsg :
        Synchronous.messages (searchProtocol (edgeMask G)) (searchInput F w rej) (2 * (m + 1)) =
          Synchronous.messages (searchProtocol (edgeMask G)) (searchInput F w rej) (2 * m) +
          Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * m)) +
          Synchronous.roundMessages (searchProtocol (edgeMask G)) (runSearch G F w rej (2 * m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      rfl
    rw [hmsg]
    have hodd := roundMessages_odd_eq_even (G := G) F w rej m
    have hstep := roundMessages_even_add_potential (G := G) F w rej m
    omega

/-- Exact single-phase occupied-slot identity relating request/reply traffic to
newly recorded rejections and filled acceptance slots. -/
theorem searchMessages_identity {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) :
    searchMessages G F w rej + 2 * rejectedCount rej =
      2 * (rejectedCount (searchRejected G F w rej) +
           acceptedCount (runSearch G F w rej (searchRounds n))) := by
  have h := messages_two_mul_add_potential (G := G) F w rej n
  have hacc0 : acceptedCount (runSearch G F w rej 0) = 0 :=
    occupied_eq_zero (fun _ _ => rfl)
  have hpot0 : searchPotential (runSearch G F w rej 0) = rejectedCount rej := by
    unfold searchPotential
    rw [hacc0, Nat.add_zero]
    rfl
  rw [hpot0] at h
  exact h

/-- Single-phase amortized occupied-slot bound. -/
theorem searchMessages_add_rejected_le {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) (rej : Fin n → Fin n → Bool) :
    searchMessages G F w rej + 2 * rejectedCount rej ≤
      2 * rejectedCount (searchRejected G F w rej) + 2 * n := by
  have hid := searchMessages_identity (G := G) F w rej
  have hacc := acceptedCount_le (runSearch G F w rej (searchRounds n))
  omega

/-- Rejection records only ever mark adjacent physical edges. -/
theorem searchRejected_adj {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (F : Forest n) (w : Sym2 (Fin n) → W) {rej : Fin n → Fin n → Bool}
    (hAdj : ∀ v u, rej v u = true → G.Adj v u) :
    ∀ v u, searchRejected G F w rej v u = true → G.Adj v u := by
  have hstep : ∀ k v u, (runSearch G F w rej (2 * k) v).rejected u = true → G.Adj v u := by
    intro k
    induction k with
    | zero => exact hAdj
    | succ k ih =>
      intro v u hu
      cases hnp : nextProbe (edgeMask G) v (runSearch G F w rej (2 * k) v) with
      | none =>
        obtain ⟨_, hrejEq⟩ := step_pair_none F w rej hnp
        rw [hrejEq] at hu
        exact ih v u hu
      | some z =>
        by_cases hlbl : F.label v = F.label z
        · obtain ⟨_, hrejEq⟩ := step_pair_reject F w rej hnp hlbl
          rw [hrejEq] at hu
          by_cases huz : u = z
          · subst huz
            exact ((nextProbe_even_iff k v u).mp hnp).2.2.1
          · simp [huz] at hu
            exact ih v u hu
        · obtain ⟨_, hrejEq⟩ := step_pair_accept F w rej hnp hlbl
          rw [hrejEq] at hu
          exact ih v u hu
  exact hstep n

/-- Persistent rejection table threaded across a sequence of search phases `Fs`,
starting empty before phase `0`. -/
def phaseRejected {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) : Nat → Fin n → Fin n → Bool
  | 0 => emptyRejected n
  | k + 1 => searchRejected G (Fs k) w (phaseRejected G w Fs k)

/-- Cumulative actual occupied request/reply slots across `phases` search phases. -/
def phasesMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) : Nat → Nat
  | 0 => 0
  | k + 1 => phasesMessages G w Fs k + searchMessages G (Fs k) w (phaseRejected G w Fs k)

theorem phaseRejected_adj {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) (k : Nat) :
    ∀ v u, phaseRejected G w Fs k v u = true → G.Adj v u := by
  induction k with
  | zero =>
    intro _ _ h
    cases h
  | succ k ih =>
    exact searchRejected_adj (Fs k) w ih

theorem phaseRejected_sound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) {Fs : Nat → Forest n}
    (hCoarse : ∀ k, Coarsens (Fs k).label (Fs (k + 1)).label) (k : Nat) :
    SoundRejected G (Fs k).label (phaseRejected G w Fs k) := by
  induction k with
  | zero => exact soundRejected_empty G (Fs 0).label
  | succ k ih =>
    exact soundRejected_coarsen (searchRejected_sound ih) (hCoarse k)

private theorem phasesMessages_le_potential {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) (phases : Nat) :
    phasesMessages G w Fs phases ≤
      2 * rejectedCount (phaseRejected G w Fs phases) + 2 * (phases * n) := by
  induction phases with
  | zero =>
    simp [phasesMessages]
  | succ k ih =>
    have hstep := searchMessages_add_rejected_le (G := G) (Fs k) w (phaseRejected G w Fs k)
    have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
    change phasesMessages G w Fs k + searchMessages G (Fs k) w (phaseRejected G w Fs k) ≤
      2 * rejectedCount (searchRejected G (Fs k) w (phaseRejected G w Fs k)) + 2 * ((k + 1) * n)
    rw [hmul]
    omega

/-- Main cumulative message bound: starting from an empty rejection table, `phases`
search phases occupy at most `2 * (directedEdgeCount G + phases * n)` request/reply slots. -/
theorem phases_message_bound {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (Fs : Nat → Forest n) (phases : Nat) :
    phasesMessages G w Fs phases ≤ 2 * (directedEdgeCount G + phases * n) := by
  have hpot := phasesMessages_le_potential (G := G) w Fs phases
  have hrej : rejectedCount (phaseRejected G w Fs phases) ≤ directedEdgeCount G :=
    rejectedCount_le_directedEdgeCount (phaseRejected_adj w Fs phases)
  omega

/-- Combined soundness, per-phase exact local minimum agreement, and cumulative
occupied-slot bound over any coarsening sequence of forests. -/
theorem coarsening_phases_correct {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {w : Sym2 (Fin n) → W} {Fs : Nat → Forest n}
    (hCoarse : ∀ k, Coarsens (Fs k).label (Fs (k + 1)).label)
    (distinct : Set.InjOn w G.edgeSet) (phases : Nat) :
    (∀ k, SoundRejected G (Fs k).label (phaseRejected G w Fs k)) ∧
    (∀ k v, searchBest G (Fs k) w (phaseRejected G w Fs k) v =
      (SyncMSTMinimum.runPhase G D (Fs k) w 1 v).best) ∧
    phasesMessages G w Fs phases ≤ 2 * (directedEdgeCount G + phases * n) :=
  ⟨fun k => phaseRejected_sound w hCoarse k,
   fun k v => phase_local_minimum (phaseRejected_sound w hCoarse k) distinct v,
   phases_message_bound w Fs phases⟩

section Continuation


/-- Resume the minimum-stage protocol at its first report clock, with each
process's outgoing candidate obtained from the probe exchange. -/
def reportProtocol {n : Nat} (edge : Fin n → Fin n → Bool) (D : Nat) :
    Synchronous.Protocol n (SyncMSTMinimum.State n W) (SyncMSTMinimum.State n W)
      (SyncMSTMinimum.Msg n W) where
  edge := edge
  init := fun _ state => state
  send := (SyncMSTMinimum.protocol edge D).send
  update := (SyncMSTMinimum.protocol edge D).update

def reportInput {n : Nat} (F : Forest n) (w : Sym2 (Fin n) → W)
    (candidate : Fin n → Option (Candidate n W)) (v : Fin n) : SyncMSTMinimum.State n W :=
  { clock := 1
    parent := F.parent v
    label := F.label v
    depth := F.depth v
    incidentWeight := fun u => w s(v, u)
    best := candidate v }

theorem reportInput_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G D F w 1 v).best) :
    reportInput F w candidate = runPhase G D F w 1 := by
  funext v
  unfold reportInput
  rw [h v]
  rfl

theorem reportRun_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G D F w 1 v).best) (t : Nat) :
    Synchronous.run (reportProtocol (edgeMask G) D) (reportInput F w candidate) t =
      runPhase G D F w (t + 1) := by
  induction t with
  | zero => exact reportInput_eq G D F w candidate h
  | succ t ih =>
    simp only [Synchronous.run_succ, ih]
    rfl

theorem reportMessages_add {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G D F w 1 v).best) (t : Nat) :
    directedEdgeCount G + Synchronous.messages (reportProtocol (edgeMask G) D)
      (reportInput F w candidate) t =
      Synchronous.messages (SyncMSTMinimum.protocol (edgeMask G) D) (forestInput F w) (t + 1) := by
  induction t with
  | zero => simpa [Synchronous.messages] using (roundMessages_zero (D := D) (F := F) w).symm
  | succ t ih =>
    simp only [Synchronous.messages, ← Nat.add_assoc, ih, reportRun_eq G D F w candidate h t]
    rfl

theorem reportMessages_eq {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {D : Nat} {F : Forest n} (hF : ValidForest G D F) (w : Sym2 (Fin n) → W)
    (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G D F w 1 v).best) :
    Synchronous.messages (reportProtocol (edgeMask G) D) (reportInput F w candidate) D =
      nonrootCount F := by
  have hcount := reportMessages_add G D F w candidate h D
  rw [messages_phase hF w] at hcount
  omega

/-- Register children from the actual reports. The original notification
adapter indexes report messages starting at logical clock one. -/
def notifyAfterProbe {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W)
    (candidate : Fin n → Option (Candidate n W)) (v : Fin n) : SyncMSTNotify.Input n W :=
  let p := reportProtocol (edgeMask G) D
  let run := Synchronous.run p (reportInput F w candidate)
  SyncMSTNotify.initFromMinimum D (run D v) (fun
    | 0 => fun _ => none
    | k + 1 => fun u => Synchronous.delivery p (run k) u v)

theorem notifyAfterProbe_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Nat) (F : Forest n) (w : Sym2 (Fin n) → W) (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G D F w 1 v).best) :
    notifyAfterProbe G D F w candidate = SyncMSTNotify.notifyInput G D F w := by
  funext v
  simp only [notifyAfterProbe, SyncMSTNotify.notifyInput, reportRun_eq G D F w candidate h]
  unfold SyncMSTNotify.initFromMinimum SyncMSTNotify.childFromTrace
  rfl

/-- After the actual report-only run, keep the notification and rerooting
protocols and retain the existing local stop guard. -/
def continuePhase {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : SyncMSTTermination.LocalConfig n)
    (candidate : Fin n → Option (Candidate n W)) : SyncMSTTermination.LocalConfig n :=
  let D := SyncMSTIteration.stageDepth n
  let notice := Synchronous.run (SyncMSTNotify.protocol (edgeMask G) D)
    (notifyAfterProbe G D cfg.forest w candidate) (D + 1)
  let done := fun v => cfg.done v || SyncMSTTermination.localStop (notice v)
  let ports := fun u v => SyncMSTNotify.localPort u (notice u) v
  let seed := fun v => SyncMSTNotify.seedLocal v (notice v)
  let newForest := SyncMSTReroot.rerootForest ports (SyncMSTReroot.rerootInput ports seed)
  { done := done
    forest :=
      { parent := fun v => if done v then cfg.forest.parent v else newForest.parent v
        label := fun v => if done v then cfg.forest.label v else newForest.label v
        depth := fun v => if done v then cfg.forest.depth v else newForest.depth v } }

theorem continuePhase_eq {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : SyncMSTTermination.LocalConfig n)
    (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G (SyncMSTIteration.stageDepth n) cfg.forest w 1 v).best) :
    continuePhase G w cfg candidate = SyncMSTTermination.stepLocal G w cfg := by
  dsimp only [continuePhase]
  rw [notifyAfterProbe_eq G _ _ w candidate h]
  rfl

theorem iterLocal_coarsens [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet)
    (k : Nat) (v u : Fin n)
    (h : (SyncMSTTermination.iterLocal G w k).forest.label v =
      (SyncMSTTermination.iterLocal G w k).forest.label u) :
    (SyncMSTTermination.iterLocal G w (k + 1)).forest.label v =
      (SyncMSTTermination.iterLocal G w (k + 1)).forest.label u := by
  rw [SyncMSTTermination.iterLocal_forest_eq connected distinct] at h ⊢
  change (SyncMSTIteration.stepForest G w (SyncMSTIteration.iterForest G w k)).label v =
    (SyncMSTIteration.stepForest G w (SyncMSTIteration.iterForest G w k)).label u
  rcases SyncMSTIteration.terminal_or_exists_ne_label (SyncMSTIteration.iterForest G w k) with ht | hn
  · rwa [SyncMSTIteration.stepForest_of_terminal G w ht]
  · rw [SyncMSTIteration.stepForest_of_not_terminal G w hn]
    have valid := SyncMSTIteration.iterForest_valid connected distinct k
    apply (SyncMSTReroot.joined_label_eq_iff valid w connected hn distinct v u).mpr
    exact (SyncMSTJoin.parentGraph_joined_reachable_iff valid w).mpr
      (Relation.ReflTransGen.single (Or.inl h))

/-- Occupied slots in the phases after the local probe search. The rerooting
protocol runs only when the local stop decisions indicate continuation. -/
def continuationMessages {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (cfg : SyncMSTTermination.LocalConfig n)
    (candidate : Fin n → Option (Candidate n W)) : Nat :=
  let D := SyncMSTIteration.stageDepth n
  let input := notifyAfterProbe G D cfg.forest w candidate
  let p := SyncMSTNotify.protocol (edgeMask G) D
  let notice := Synchronous.run p input (D + 1)
  let ports := fun u v => SyncMSTNotify.localPort u (notice u) v
  let seed := fun v => SyncMSTNotify.seedLocal v (notice v)
  let rerootMessages :=
    if (List.finRange n).any (fun v => !(cfg.done v || SyncMSTTermination.localStop (notice v))) then
      Synchronous.messages (SyncMSTReroot.protocol ports) (SyncMSTReroot.rerootInput ports seed)
        (n - 1)
    else 0
  Synchronous.messages (reportProtocol (edgeMask G) D) (reportInput cfg.forest w candidate) D +
    Synchronous.messages p input (D + 1) + rerootMessages

theorem continuationMessages_le [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) (k : Nat)
    (candidate : Fin n → Option (Candidate n W))
    (h : ∀ v, candidate v = (runPhase G (SyncMSTIteration.stageDepth n)
      (SyncMSTTermination.iterLocal G w k).forest w 1 v).best) :
    continuationMessages G w (SyncMSTTermination.iterLocal G w k) candidate ≤ 3 * n := by
  let cfg := SyncMSTTermination.iterLocal G w k
  have hv := SyncMSTTermination.iterLocal_valid connected distinct k
  have hf := SyncMSTTermination.iterLocal_forest_eq connected distinct k
  have hi := SyncMSTIteration.stageInvariant connected distinct k
  have hc : GHS.HasLightestCuts G w (SyncMSTJoin.parentGraph hv) := by
    rw [SyncMSTIteration.parentGraph_congr hf hv hi.valid]
    exact hi.certified
  change continuationMessages G w cfg candidate ≤ _
  dsimp only [continuationMessages]
  rw [reportMessages_eq hv w candidate h, notifyAfterProbe_eq G _ _ w candidate h]
  have hreport := SyncMSTIteration.nonrootCount_le cfg.forest
  have hnotice := SyncMSTNotify.messages_notify_le hv w
  change nonrootCount cfg.forest + SyncMSTIteration.notifyStageMessages G w cfg.forest +
    (if (List.finRange n).any (fun v => !SyncMSTTermination.nextDone G w cfg v) then
      SyncMSTIteration.rerootStageMessages G w cfg.forest else 0) ≤ _
  split
  · rename_i hsome
    rcases SyncMSTIteration.terminal_or_exists_ne_label cfg.forest with ht | hn
    · obtain ⟨v, _, hv'⟩ := List.any_eq_true.mp hsome
      have hd : SyncMSTTermination.nextDone G w cfg v = true := by
        unfold SyncMSTTermination.nextDone
        rw [(SyncMSTTermination.stopped_boundary_iff hv w connected v).mpr ht]
        simp
      simp [hd] at hv'
    · have hrr : SyncMSTIteration.rerootStageMessages G w cfg.forest ≤ n :=
        SyncMSTReroot.joined_messages_le_n hv w connected hn distinct hc (n - 1)
      change SyncMSTIteration.notifyStageMessages G w cfg.forest ≤ n at hnotice
      omega
  · change SyncMSTIteration.notifyStageMessages G w cfg.forest ≤ n at hnotice
    omega

end Continuation

section Iteration

/-- Phase-boundary state of the optimized execution, including the durable
rejections owned by each process. -/
structure ProbeConfig (n : Nat) where
  localConfig : SyncMSTTermination.LocalConfig n
  rejected : Fin n → Fin n → Bool
  rounds : Nat
  messages : Nat

def probeStep {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) (state : ProbeConfig n) : ProbeConfig n :=
  let cfg := state.localConfig
  if (List.finRange n).any (fun v => !cfg.done v) then
    let best := searchBest G cfg.forest w state.rejected
    let next := continuePhase G w cfg best
    let D := stageDepth n
    let rerootRounds := if (List.finRange n).any (fun v => !next.done v) then n - 1 else 0
    { localConfig := next
      rejected := searchRejected G cfg.forest w state.rejected
      rounds := state.rounds + (searchRounds n + D + (D + 1) + rerootRounds)
      messages := state.messages + (searchMessages G cfg.forest w state.rejected +
        continuationMessages G w cfg best) }
  else state

/-- Run the probe-based search and the existing locally guarded continuation
from singleton fragments with empty local rejection records. -/
def probeRun {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) : Nat → ProbeConfig n
  | 0 => ⟨SyncMSTTermination.initConfig n, emptyRejected n, 0, 0⟩
  | k + 1 => probeStep G w (probeRun G w k)

private theorem probeRun_invariant [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) (k : Nat) :
    let s := probeRun G w k
    s.localConfig = iterLocal G w k ∧
    SoundRejected G s.localConfig.forest.label s.rejected ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * rejectedCount s.rejected + k * (5 * n) := by
  induction k with
  | zero =>
    refine ⟨rfl, soundRejected_empty G _, ?_, ?_⟩
    · simp [probeRun]
    · simp [probeRun, rejectedCount_empty]
  | succ k ih =>
    let s := probeRun G w k
    obtain ⟨heq, hsound, hrounds, hmessages⟩ := ih
    change s.localConfig = iterLocal G w k at heq
    change SoundRejected G s.localConfig.forest.label s.rejected at hsound
    change s.rounds ≤ k * (5 * n) at hrounds
    change s.messages ≤ 2 * rejectedCount s.rejected + k * (5 * n) at hmessages
    change (probeStep G w s).localConfig = iterLocal G w (k + 1) ∧
      SoundRejected G (probeStep G w s).localConfig.forest.label (probeStep G w s).rejected ∧
      (probeStep G w s).rounds ≤ (k + 1) * (5 * n) ∧
      (probeStep G w s).messages ≤ 2 * rejectedCount (probeStep G w s).rejected + (k + 1) * (5 * n)
    have hbudget : (k + 1) * (5 * n) = k * (5 * n) + 5 * n := by
      rw [Nat.add_mul, Nat.one_mul]
    by_cases hactive : (List.finRange n).any (fun v => !s.localConfig.done v) = true
    · have hbest (v : Fin n) := phase_local_minimum (D := stageDepth n) hsound distinct v
      have hnext := continuePhase_eq G w s.localConfig
        (searchBest G s.localConfig.forest w s.rejected) hbest
      have hcfg : (probeStep G w s).localConfig = iterLocal G w (k + 1) := by
        dsimp only [probeStep]
        rw [ite_eq_left hactive]
        change continuePhase G w s.localConfig
          (searchBest G s.localConfig.forest w s.rejected) = stepLocal G w (iterLocal G w k)
        rw [hnext, heq]
      refine ⟨hcfg, ?_, ?_, ?_⟩
      · have hcoarse : Coarsens s.localConfig.forest.label
            (iterLocal G w (k + 1)).forest.label := by
          rw [heq]
          exact iterLocal_coarsens connected distinct k
        rw [hcfg]
        simp only [probeStep, ite_eq_left hactive]
        exact soundRejected_coarsen (searchRejected_sound hsound) hcoarse
      · rw [hbudget]
        simp only [probeStep, ite_eq_left hactive]
        apply Nat.add_le_add hrounds
        unfold searchRounds stageDepth
        obtain ⟨v⟩ := connected.nonempty
        have hn := v.isLt
        split <;> omega
      · have hsearch := searchMessages_add_rejected_le (G := G) s.localConfig.forest w s.rejected
        have hrest : continuationMessages G w s.localConfig
              (searchBest G s.localConfig.forest w s.rejected) ≤ 3 * n := by
          rw [heq] at hbest ⊢
          exact continuationMessages_le connected distinct k _ hbest
        simp only [probeStep, ite_eq_left hactive, hbudget]
        omega
    · have hall (v : Fin n) : s.localConfig.done v = true := by
        cases h : s.localConfig.done v with
        | true => rfl
        | false => exact False.elim (hactive (List.any_eq_true.mpr
            ⟨v, List.mem_finRange v, by simp [h]⟩))
      have hstep := stepLocal_eq_of_all_done G w hall
      have hcfg : iterLocal G w (k + 1) = s.localConfig := by
        change stepLocal G w (iterLocal G w k) = s.localConfig
        rw [← heq]
        exact hstep
      simp only [probeStep, ite_eq_right hactive, hcfg, hbudget]
      exact ⟨True.intro, hsound, by omega, by omega⟩

theorem probeRun_boundary_eq [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) (k : Nat) :
    (probeRun G w k).localConfig = iterLocal G w k :=
  (probeRun_invariant connected distinct k).1

/-- The optimized run halts locally with a minimum spanning tree. Its actual
occupied message slots include both the probe traffic and the subsequent tree
protocols. -/
theorem syncMST_rejection_log2_succ [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) :
    let k := Nat.log2 n + 1
    let s := probeRun G w k
    (∀ v, s.localConfig.done v = true) ∧
    (∃ hF : ValidForest G (stageDepth n) s.localConfig.forest,
      GHS.IsMinimumTree G w (parentGraph hF)) ∧
    s.rounds ≤ k * (5 * n) ∧
    s.messages ≤ 2 * directedEdgeCount G + k * (5 * n) := by
  dsimp only
  have hBase := syncMST_local_log2_succ connected distinct
  dsimp only at hBase
  obtain ⟨hd, _, _, _, _, _, hmst, _, _⟩ := hBase
  obtain ⟨heq, hs, hr, hm⟩ := probeRun_invariant connected distinct (Nat.log2 n + 1)
  have hedge := rejectedCount_le_directedEdgeCount (fun v u hu => (hs v u hu).1)
  refine ⟨?_, ?_, hr, by omega⟩
  · simpa only [heq] using hd
  · rw [heq]
    exact ⟨iterLocal_valid connected distinct (Nat.log2 n + 1), hmst⟩

theorem probeRun_frozen [AddCommMonoid W] [IsOrderedCancelAddMonoid W]
    {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {w : Sym2 (Fin n) → W}
    (connected : G.Connected) (distinct : Set.InjOn w G.edgeSet) (more : Nat) :
    probeRun G w (Nat.log2 n + 1 + more) = probeRun G w (Nat.log2 n + 1) := by
  have hdone := (syncMST_rejection_log2_succ connected distinct).1
  have hquiet : (List.finRange n).any
      (fun v => !(probeRun G w (Nat.log2 n + 1)).localConfig.done v) = false := by
    cases h : (List.finRange n).any
      (fun v => !(probeRun G w (Nat.log2 n + 1)).localConfig.done v) with
    | false => rfl
    | true =>
      obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h
      simp [hdone v] at hv
  induction more with
  | zero => rfl
  | succ j ih =>
    change probeStep G w (probeRun G w (Nat.log2 n + 1 + j)) = _
    rw [ih]
    simp [probeStep, hquiet]

end Iteration

end DistributedAlgorithms.SyncMSTRejection
