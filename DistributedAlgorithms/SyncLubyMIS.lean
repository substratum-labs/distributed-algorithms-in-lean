import DistributedAlgorithms.SynchronousRandom

namespace DistributedAlgorithms.SyncLubyMIS

open DistributedAlgorithms.SynchronousIO
open DistributedAlgorithms.SynchronousRandom

/-!
# Three-Round Synchronous Luby MIS Protocol (`SyncLubyMIS`)

Arbitrary-tape deterministic correctness of the three-round local Luby maximal independent set
protocol over finite undirected loopless Boolean graphs on `Fin n`, implemented directly as a
`SynchronousIO.Protocol` with all communication routed through `SynchronousIO.delivery`.

Each phase `k` occupies three synchronous rounds:
* Round `3 * k` (Round 1): active vertices consume their local priority sample in `prepare`,
  send that priority along remaining neighbor ports, and become winners iff their priority is
  strictly larger than all priorities received from those ports.
* Round `3 * k + 1` (Round 2): winners notify their remaining neighbor ports; active
  non-winners that hear a winner notification become losers, while the rest become survivors.
* Round `3 * k + 2` (Round 3): losers notify their remaining neighbor ports; winners stop
  permanently with observable `some true`, losers stop permanently with observable `some false`,
  and survivors delete loser ports before entering the next phase as active vertices.
-/

/-! ## Core Decidability & Boolean Helpers -/

private theorem decide_true_iff (p : Prop) [Decidable p] :
    decide p = true ↔ p :=
  ⟨of_decide_eq_true, decide_eq_true⟩

private theorem decide_false_iff (p : Prop) [Decidable p] :
    decide p = false ↔ ¬ p :=
  ⟨of_decide_eq_false, decide_eq_false⟩

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (h.mpr rfl))
  · exact False.elim (Bool.noConfusion (h.mp rfl))
  · rfl

private theorem and_eq_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem not_eq_true_iff (a : Bool) : (!a) = true ↔ a = false := by
  cases a
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

private theorem and_false_eq (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem exists_of_not_forall_not_fin :
    ∀ {n : Nat} {P : Fin n → Prop} (_dec : DecidablePred P),
      (¬ ∀ i : Fin n, ¬ P i) → ∃ i : Fin n, P i
  | 0, _, _, h => False.elim (h fun i => Fin.elim0 i)
  | n + 1, P, dec, h =>
    match dec 0 with
    | Decidable.isTrue h0 => ⟨0, h0⟩
    | Decidable.isFalse h0 =>
      have h' : ¬ ∀ j : Fin n, ¬ P j.succ := fun hall =>
        h fun i => Fin.cases (motive := fun k => ¬ P k) h0 hall i
      let ⟨j, hj⟩ := exists_of_not_forall_not_fin (fun j => dec j.succ) h'
      ⟨j.succ, hj⟩

private theorem not_forall_not_fin_iff {n : Nat} (P : Fin n → Prop) [dec : DecidablePred P] :
    (¬ ∀ i : Fin n, ¬ P i) ↔ ∃ i : Fin n, P i :=
  ⟨exists_of_not_forall_not_fin dec, fun ⟨i, hi⟩ hall => hall i hi⟩

/-! ## Graph Assumptions, Priorities, and Tapes -/

/-- A finite Boolean adjacency matrix on `Fin n` is undirected and loopless. -/
structure UndirectedLoopless {n : Nat} (edge : Fin n → Fin n → Bool) : Prop where
  symm : ∀ u v : Fin n, edge u v = edge v u
  loopless : ∀ v : Fin n, edge v v = false

/-- Local priority values `Fin (max 1 (n ^ 4))`, representing `1 .. n^4` via `+ 1`
(with `n = 0` giving a harmless inhabited `Fin 1`). -/
abbrev Priority (n : Nat) : Type := Fin (max 1 (n ^ 4))

/-- The `1 .. n^4` integer priority represented by `p : Priority n`. -/
def priorityValue {n : Nat} (p : Priority n) : Nat := p.val + 1

theorem priorityValue_lt_iff {n : Nat} (p q : Priority n) :
    priorityValue p < priorityValue q ↔ p < q := by
  unfold priorityValue
  exact ⟨Nat.lt_of_succ_lt_succ, Nat.succ_lt_succ⟩

/-- A realized synchronous random tape assigning a local priority sample per round and vertex. -/
abbrev Tape (n : Nat) : Type := Schedule n (Priority n)

/-! ## Actual Three-Round Local `SynchronousIO.Protocol` -/

/-- Messages sent across reliable directed edges in the three rounds of a phase. -/
inductive Message (n : Nat) where
  | priority (p : Priority n)
  | winner
  | loser
  deriving DecidableEq

/-- Local phase/status state of a vertex. -/
inductive Status (n : Nat) where
  | activeR1
  | sampledR1 (prio : Priority n)
  | winnerR2
  | undecidedR2
  | winnerR3
  | loserR3
  | survivorR3
  | stopped (inMIS : Bool)
  deriving DecidableEq

/-- Local state stored at each vertex: current phase/status and remaining neighbor ports. -/
structure LocalState (n : Nat) where
  status : Status n
  ports : Fin n → Bool

/-- Whether local priority `p` strictly beats any priority actually received from port `u`. -/
def beatsPort {n : Nat} (ports : Fin n → Bool) (p : Priority n)
    (inbox : Fin n → Option (Message n)) (u : Fin n) : Bool :=
  if ports u then
    match inbox u with
    | some (.priority q) => decide (q < p)
    | _ => true
  else
    true

/-- Round-1 local winner test: `p` is strictly larger than all priorities received from ports. -/
def isRound1Winner {n : Nat} (ports : Fin n → Bool) (p : Priority n)
    (inbox : Fin n → Option (Message n)) : Bool :=
  decide (∀ u : Fin n, beatsPort ports p inbox u = true)

/-- Round-2 local loser test: heard a `winner` notification from an existing port. -/
def heardWinner {n : Nat} (ports : Fin n → Bool)
    (inbox : Fin n → Option (Message n)) : Bool :=
  decide (¬ ∀ u : Fin n, ¬ (ports u = true ∧ inbox u = some .winner))

theorem heardWinner_eq_true_iff {n : Nat} (ports : Fin n → Bool)
    (inbox : Fin n → Option (Message n)) :
    heardWinner ports inbox = true ↔
      ∃ u : Fin n, ports u = true ∧ inbox u = some .winner := by
  unfold heardWinner
  exact Iff.trans (decide_true_iff _)
    (not_forall_not_fin_iff (fun u => ports u = true ∧ inbox u = some .winner))

/-- Initial local state: active in round 1 with the graph's neighbor ports. -/
def lubyInit {n : Nat} (edge : Fin n → Fin n → Bool) (v : Fin n) (_ : Unit) : LocalState n where
  status := .activeR1
  ports := edge v

/-- Pre-send sampling step: only active round-1 vertices consume their priority sample. -/
def lubyPrepare {n : Nat} (_v : Fin n) (st : LocalState n) (env : Priority n) : LocalState n :=
  match st.status with
  | .activeR1 => { st with status := .sampledR1 env }
  | _ => st

/-- Outgoing message along port `u` from the prepared state; stopped vertices never send. -/
def lubySend {n : Nat} (_v : Fin n) (st : LocalState n) (u : Fin n) : Option (Message n) :=
  match st.status with
  | .sampledR1 p => if st.ports u then some (.priority p) else none
  | .winnerR2 => if st.ports u then some .winner else none
  | .loserR3 => if st.ports u then some .loser else none
  | _ => none

/-- Local state update from the prepared state and sender-indexed inbox. -/
def lubyUpdate {n : Nat} (_v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) : LocalState n :=
  match st.status with
  | .sampledR1 p =>
    if isRound1Winner st.ports p inbox then
      { st with status := .winnerR2 }
    else
      { st with status := .undecidedR2 }
  | .winnerR2 =>
    { st with status := .winnerR3 }
  | .undecidedR2 =>
    if heardWinner st.ports inbox then
      { st with status := .loserR3 }
    else
      { st with status := .survivorR3 }
  | .winnerR3 =>
    { status := .stopped true, ports := fun _ => false }
  | .loserR3 =>
    { status := .stopped false, ports := fun _ => false }
  | .survivorR3 =>
    { status := .activeR1
      ports := fun u => st.ports u && decide (inbox u ≠ some .loser) }
  | .activeR1 => st
  | .stopped _ => st

/-- Boundary observation: `some true` for selected winners, `some false` for rejected losers,
`none` while undecided. -/
def lubyObserve {n : Nat} (_v : Fin n) (st : LocalState n) : Option Bool :=
  match st.status with
  | .stopped d => some d
  | _ => none

/-- The actual three-round local Luby MIS `SynchronousIO.Protocol`. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n Unit (Priority n) (LocalState n) (Message n) Bool where
  edge := edge
  init := lubyInit edge
  prepare := lubyPrepare
  send := lubySend
  update := lubyUpdate
  observe := lubyObserve

/-- Execution of the actual protocol on `edge` conditioned on realized tape `tape`. -/
def exec {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) :
    Nat → Fin n → LocalState n :=
  SynchronousIO.run (protocol edge) (fun _ => ()) tape

/-- External decision API: observed output of vertex `v` at round boundary `t`,
with `some true` selecting `v` into the MIS and `some false` rejecting `v`. -/
def decision {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n)
    (t : Nat) (v : Fin n) : Option Bool :=
  SynchronousIO.output (protocol edge) (fun _ => ()) tape t v

/-- Boolean indicator of vertices selected into the MIS (`some true`) at boundary `t`. -/
def selectedAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n)
    (t : Nat) (v : Fin n) : Bool :=
  match decision edge tape t v with
  | some true => true
  | _ => false

theorem selectedAt_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n)
    (t : Nat) (v : Fin n) :
    selectedAt edge tape t v = true ↔ decision edge tape t v = some true := by
  unfold selectedAt
  cases decision edge tape t v with
  | none => simp
  | some b => cases b <;> simp

/-! ## Local Transition Support Lemmas -/

private theorem lubyPrepare_activeR1 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .activeR1) :
    lubyPrepare v st env = { st with status := .sampledR1 env } := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_winnerR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .winnerR2) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_undecidedR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .undecidedR2) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_winnerR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .winnerR3) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_loserR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .loserR3) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_survivorR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (h : st.status = .survivorR3) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubyPrepare_stopped {n : Nat} (v : Fin n) (st : LocalState n)
    (env : Priority n) (d : Bool) (h : st.status = .stopped d) :
    lubyPrepare v st env = st := by
  unfold lubyPrepare
  rw [h]

private theorem lubySend_sampledR1 {n : Nat} (v : Fin n) (st : LocalState n)
    (p : Priority n) (u : Fin n) (h : st.status = .sampledR1 p) :
    lubySend v st u = if st.ports u then some (.priority p) else none := by
  unfold lubySend
  rw [h]

private theorem lubySend_winnerR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (h : st.status = .winnerR2) :
    lubySend v st u = if st.ports u then some .winner else none := by
  unfold lubySend
  rw [h]

private theorem lubySend_undecidedR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (h : st.status = .undecidedR2) :
    lubySend v st u = none := by
  unfold lubySend
  rw [h]

private theorem lubySend_winnerR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (h : st.status = .winnerR3) :
    lubySend v st u = none := by
  unfold lubySend
  rw [h]

private theorem lubySend_loserR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (h : st.status = .loserR3) :
    lubySend v st u = if st.ports u then some .loser else none := by
  unfold lubySend
  rw [h]

private theorem lubySend_survivorR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (h : st.status = .survivorR3) :
    lubySend v st u = none := by
  unfold lubySend
  rw [h]

private theorem lubySend_stopped {n : Nat} (v : Fin n) (st : LocalState n)
    (u : Fin n) (d : Bool) (h : st.status = .stopped d) :
    lubySend v st u = none := by
  unfold lubySend
  rw [h]

private theorem lubyUpdate_sampledR1 {n : Nat} (v : Fin n) (st : LocalState n)
    (p : Priority n) (inbox : Fin n → Option (Message n)) (h : st.status = .sampledR1 p) :
    lubyUpdate v st inbox =
      if isRound1Winner st.ports p inbox then
        { st with status := .winnerR2 }
      else
        { st with status := .undecidedR2 } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_winnerR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (h : st.status = .winnerR2) :
    lubyUpdate v st inbox = { st with status := .winnerR3 } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_undecidedR2 {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (h : st.status = .undecidedR2) :
    lubyUpdate v st inbox =
      if heardWinner st.ports inbox then
        { st with status := .loserR3 }
      else
        { st with status := .survivorR3 } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_winnerR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (h : st.status = .winnerR3) :
    lubyUpdate v st inbox = { status := .stopped true, ports := fun _ => false } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_loserR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (h : st.status = .loserR3) :
    lubyUpdate v st inbox = { status := .stopped false, ports := fun _ => false } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_survivorR3 {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (h : st.status = .survivorR3) :
    lubyUpdate v st inbox =
      { status := .activeR1
        ports := fun u => st.ports u && decide (inbox u ≠ some .loser) } := by
  unfold lubyUpdate
  rw [h]

private theorem lubyUpdate_stopped {n : Nat} (v : Fin n) (st : LocalState n)
    (inbox : Fin n → Option (Message n)) (d : Bool) (h : st.status = .stopped d) :
    lubyUpdate v st inbox = st := by
  unfold lubyUpdate
  rw [h]

/-! ## Permanence and Silence of Stopped Vertices -/

theorem stopped_delivery_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (env : Fin n → Priority n) (s : Fin n → LocalState n)
    (u v : Fin n) (d : Bool) (h : (s u).status = .stopped d) :
    delivery (protocol edge) env s u v = none := by
  change (if edge u v then lubySend u (lubyPrepare u (s u) (env u)) v else none) = none
  rw [lubyPrepare_stopped u (s u) (env u) d h, lubySend_stopped u (s u) v d h]
  cases edge u v <;> rfl

theorem stopped_step_eq {n : Nat} (edge : Fin n → Fin n → Bool)
    (env : Fin n → Priority n) (s : Fin n → LocalState n)
    (v : Fin n) (d : Bool) (h : (s v).status = .stopped d) :
    step (protocol edge) env s v = s v := by
  change lubyUpdate v (lubyPrepare v (s v) (env v)) _ = s v
  rw [lubyPrepare_stopped v (s v) (env v) d h, lubyUpdate_stopped v (s v) _ d h]

theorem stopped_exec_add {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) (t m : Nat) (v : Fin n) (d : Bool)
    (h : (exec edge tape t v).status = .stopped d) :
    exec edge tape (t + m) v = exec edge tape t v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : exec edge tape (t + (m + 1)) v =
        step (protocol edge) (tape (t + m)) (exec edge tape (t + m)) v := by
      rw [← Nat.add_assoc]
      rfl
    rw [hstep]
    have hcur : (exec edge tape (t + m) v).status = .stopped d := by
      rw [ih]
      exact h
    exact (stopped_step_eq edge (tape (t + m)) (exec edge tape (t + m)) v d hcur).trans ih

theorem stopped_exec_le {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) {t t' : Nat} (hle : t ≤ t') (v : Fin n) (d : Bool)
    (h : (exec edge tape t v).status = .stopped d) :
    exec edge tape t' v = exec edge tape t v := by
  have hadd : t + (t' - t) = t' := Nat.add_sub_of_le hle
  rw [← hadd]
  exact stopped_exec_add edge tape t (t' - t) v d h

theorem decision_eq_some_iff_stopped {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) (t : Nat) (v : Fin n) (d : Bool) :
    decision edge tape t v = some d ↔ (exec edge tape t v).status = .stopped d := by
  change lubyObserve v (exec edge tape t v) = some d ↔ _
  unfold lubyObserve
  cases (exec edge tape t v).status <;> simp

/-- Once a vertex emits a decision `some d`, its output never changes at any later round. -/
theorem decision_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) {t t' : Nat} (hle : t ≤ t') (v : Fin n) (d : Bool)
    (h : decision edge tape t v = some d) :
    decision edge tape t' v = some d := by
  have hst : (exec edge tape t v).status = .stopped d :=
    (decision_eq_some_iff_stopped edge tape t v d).mp h
  have heq : exec edge tape t' v = exec edge tape t v :=
    stopped_exec_le edge tape hle v d hst
  exact (decision_eq_some_iff_stopped edge tape t' v d).mpr (by rw [heq]; exact hst)

/-- Once a vertex emits a decision, it never sends any message in that or any later round. -/
theorem decided_never_sends {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) {t t' : Nat} (hle : t ≤ t') (u v : Fin n) (d : Bool)
    (h : decision edge tape t u = some d) :
    (observeRound (protocol edge) (fun _ => ()) tape t').deliveries u v = none := by
  have hst : (exec edge tape t' u).status = .stopped d :=
    (decision_eq_some_iff_stopped edge tape t' u d).mp (decision_persistent edge tape hle u d h)
  exact stopped_delivery_none edge (tape t') (exec edge tape t') u v d hst

/-! ## Independent Set and Maximal Independent Set Definitions -/

/-- A Boolean vertex subset `S` is an independent set with respect to `edge`. -/
def IsIndependentSet {n : Nat} (edge : Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, S u = true → S v = true → edge u v = false

/-- A Boolean vertex subset `S` is a maximal independent set: it is independent and every
unselected vertex is adjacent to a selected vertex. -/
def IsMaximalIndependentSet {n : Nat} (edge : Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  IsIndependentSet edge S ∧
    ∀ v : Fin n, S v = false → ∃ u : Fin n, edge v u = true ∧ S u = true

/-- A maximal independent set admits no strictly larger independent superset. -/
theorem IsMaximalIndependentSet.no_strict_superset {n : Nat} {edge : Fin n → Fin n → Bool}
    {S T : Fin n → Bool}
    (hMIS : IsMaximalIndependentSet edge S)
    (hT : IsIndependentSet edge T)
    (hsub : ∀ v : Fin n, S v = true → T v = true) :
    ∀ v : Fin n, T v = S v := by
  intro v
  cases hSv : S v with
  | true => exact hsub v hSv
  | false =>
    cases hTv : T v with
    | false => rfl
    | true =>
      have ⟨u, huv, hSu⟩ := hMIS.2 v hSv
      have hTu : T u = true := hsub u hSu
      have hno : edge v u = false := hT v u hTv hTu
      rw [huv] at hno
      exact Bool.noConfusion hno

/-- Conversely, an inclusion-maximal independent set on an undirected loopless graph satisfies
`IsMaximalIndependentSet`. -/
theorem IsMaximalIndependentSet.of_no_strict_superset {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) {S : Fin n → Bool}
    (hInd : IsIndependentSet edge S)
    (hMax : ∀ T : Fin n → Bool, IsIndependentSet edge T →
      (∀ v : Fin n, S v = true → T v = true) → ∀ v : Fin n, T v = S v) :
    IsMaximalIndependentSet edge S := by
  refine ⟨hInd, fun v hSv => ?_⟩
  let P : Fin n → Prop := fun u => edge v u = true ∧ S u = true
  by_cases h : ∀ u : Fin n, ¬ P u
  · exfalso
    let T : Fin n → Bool := fun w => if w = v then true else S w
    have hTind : IsIndependentSet edge T := by
      intro x y hTx hTy
      by_cases hx : x = v
      · by_cases hy : y = v
        · rw [hx, hy]
          exact hG.loopless v
        · have hSy : S y = true := by
            dsimp only [T] at hTy
            rw [ite_eq_right hy] at hTy
            exact hTy
          cases hExy : edge x y with
          | false => rfl
          | true =>
            rw [hx] at hExy
            exact False.elim (h y ⟨hExy, hSy⟩)
      · have hSx : S x = true := by
          dsimp only [T] at hTx
          rw [ite_eq_right hx] at hTx
          exact hTx
        by_cases hy : y = v
        · cases hExy : edge x y with
          | false => rfl
          | true =>
            rw [hy] at hExy
            have hEvx : edge v x = true := (hG.symm x v).symm.trans hExy
            exact False.elim (h x ⟨hEvx, hSx⟩)
        · have hSy : S y = true := by
            dsimp only [T] at hTy
            rw [ite_eq_right hy] at hTy
            exact hTy
          exact hInd x y hSx hSy
    have hsub : ∀ w : Fin n, S w = true → T w = true := by
      intro w hSw
      dsimp only [T]
      by_cases hw : w = v
      · rw [ite_eq_left hw]
      · rw [ite_eq_right hw]
        exact hSw
    have heq := hMax T hTind hsub v
    dsimp only [T] at heq
    rw [ite_eq_left rfl, hSv] at heq
    exact Bool.noConfusion heq
  · exact (not_forall_not_fin_iff P).mp h

/-! ## Explicit Boolean Phase Specification and Remaining Induced Graph -/

/-- Remaining induced graph on the active vertex set `active`. -/
def remainingEdge {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (u v : Fin n) : Bool :=
  active u && active v && edge u v

theorem remainingEdge_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (u v : Fin n) :
    remainingEdge edge active u v = true ↔
      active u = true ∧ active v = true ∧ edge u v = true := by
  unfold remainingEdge
  rw [and_eq_true_iff, and_eq_true_iff]
  exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨ha, hb, hc⟩, fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hb⟩, hc⟩⟩

theorem remainingEdge_undirectedLoopless {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (active : Fin n → Bool) :
    UndirectedLoopless (remainingEdge edge active) where
  symm u v := by
    unfold remainingEdge
    rw [hG.symm u v]
    cases active u <;> cases active v <;> cases edge v u <;> rfl
  loopless v := by
    unfold remainingEdge
    rw [hG.loopless v]
    cases active v <;> rfl

/-- Explicit Boolean winner set: strict local maxima of `prio` on the active induced graph. -/
def phaseWinner {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) : Bool :=
  active v && decide (∀ u : Fin n, active u = true → edge v u = true → prio u < prio v)

/-- Explicit Boolean loser set: active vertices adjacent to a round-1 winner. -/
def phaseLoser {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) : Bool :=
  active v &&
    decide (¬ ∀ u : Fin n, ¬ (edge v u = true ∧ phaseWinner edge active prio u = true))

/-- Explicit next active set: excludes both winners and losers. -/
def nextActive {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) : Bool :=
  active v && !phaseWinner edge active prio v && !phaseLoser edge active prio v

/-- Explicit one-phase decision update: winners emit `some true`, losers emit `some false`,
and all other vertices retain their prior decision. -/
def nextDecision {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n)
    (dec : Fin n → Option Bool) (v : Fin n) : Option Bool :=
  if phaseWinner edge active prio v then
    some true
  else if phaseLoser edge active prio v then
    some false
  else
    dec v

theorem phaseWinner_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) :
    phaseWinner edge active prio v = true ↔
      active v = true ∧ ∀ u : Fin n, active u = true → edge v u = true → prio u < prio v := by
  unfold phaseWinner
  rw [and_eq_true_iff, decide_true_iff]

theorem phaseWinner_eq_true_iff_remainingEdge {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) :
    phaseWinner edge active prio v = true ↔
      active v = true ∧ ∀ u : Fin n, remainingEdge edge active v u = true → prio u < prio v := by
  rw [phaseWinner_eq_true_iff]
  constructor
  · intro ⟨hAv, hmax⟩
    refine ⟨hAv, fun u hrem => ?_⟩
    have ⟨_, hAu, hEvu⟩ := (remainingEdge_eq_true_iff edge active v u).mp hrem
    exact hmax u hAu hEvu
  · intro ⟨hAv, hmax⟩
    refine ⟨hAv, fun u hAu hEvu => ?_⟩
    exact hmax u ((remainingEdge_eq_true_iff edge active v u).mpr ⟨hAv, hAu, hEvu⟩)

theorem phaseWinner_active {n : Nat} {edge : Fin n → Fin n → Bool}
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (h : phaseWinner edge active prio v = true) :
    active v = true :=
  ((phaseWinner_eq_true_iff edge active prio v).mp h).1

theorem phaseWinner_false_of_inactive {n : Nat} {edge : Fin n → Fin n → Bool}
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (h : active v = false) :
    phaseWinner edge active prio v = false := by
  unfold phaseWinner
  rw [h]
  rfl

theorem phaseLoser_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) :
    phaseLoser edge active prio v = true ↔
      active v = true ∧ ∃ u : Fin n, edge v u = true ∧ phaseWinner edge active prio u = true := by
  unfold phaseLoser
  rw [and_eq_true_iff, decide_true_iff,
    not_forall_not_fin_iff (fun u => edge v u = true ∧ phaseWinner edge active prio u = true)]

theorem phaseLoser_eq_true_iff_remainingEdge {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) :
    phaseLoser edge active prio v = true ↔
      ∃ u : Fin n, remainingEdge edge active v u = true ∧ phaseWinner edge active prio u = true := by
  rw [phaseLoser_eq_true_iff]
  constructor
  · intro ⟨hAv, u, hEvu, hWu⟩
    exact ⟨u, (remainingEdge_eq_true_iff edge active v u).mpr ⟨hAv, phaseWinner_active hWu, hEvu⟩, hWu⟩
  · intro ⟨u, hrem, hWu⟩
    have ⟨hAv, _, hEvu⟩ := (remainingEdge_eq_true_iff edge active v u).mp hrem
    exact ⟨hAv, u, hEvu, hWu⟩

theorem phaseLoser_active {n : Nat} {edge : Fin n → Fin n → Bool}
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (h : phaseLoser edge active prio v = true) :
    active v = true :=
  ((phaseLoser_eq_true_iff edge active prio v).mp h).1

theorem phaseLoser_false_of_inactive {n : Nat} {edge : Fin n → Fin n → Bool}
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (h : active v = false) :
    phaseLoser edge active prio v = false := by
  unfold phaseLoser
  rw [h]
  rfl

theorem nextActive_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (v : Fin n) :
    nextActive edge active prio v = true ↔
      active v = true ∧
      phaseWinner edge active prio v = false ∧
      phaseLoser edge active prio v = false := by
  unfold nextActive
  rw [and_eq_true_iff, and_eq_true_iff, not_eq_true_iff, not_eq_true_iff]
  exact ⟨fun ⟨⟨ha, hw⟩, hl⟩ => ⟨ha, hw, hl⟩, fun ⟨ha, hw, hl⟩ => ⟨⟨ha, hw⟩, hl⟩⟩

theorem phaseWinner_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    (active : Fin n → Bool) (prio : Fin n → Priority n) :
    IsIndependentSet edge (phaseWinner edge active prio) := by
  intro u v hWu hWv
  cases hE : edge u v with
  | false => rfl
  | true =>
    have ⟨hAu, hmaxU⟩ := (phaseWinner_eq_true_iff edge active prio u).mp hWu
    have ⟨hAv, hmaxV⟩ := (phaseWinner_eq_true_iff edge active prio v).mp hWv
    have h1 : prio v < prio u := hmaxU v hAv hE
    have hEvu : edge v u = true := (hG.symm u v).symm.trans hE
    have h2 : prio u < prio v := hmaxV u hAu hEvu
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans h1 h2))

theorem equal_adjacent_priorities_no_winner {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {active : Fin n → Bool} {prio : Fin n → Priority n} {u v : Fin n}
    (hAu : active u = true) (hAv : active v = true)
    (hE : edge u v = true) (hEq : prio u = prio v) :
    phaseWinner edge active prio u = false ∧ phaseWinner edge active prio v = false := by
  constructor
  · cases hWu : phaseWinner edge active prio u with
    | false => rfl
    | true =>
      have ⟨_, hmax⟩ := (phaseWinner_eq_true_iff edge active prio u).mp hWu
      have hlt : prio v < prio u := hmax v hAv hE
      rw [hEq] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
  · cases hWv : phaseWinner edge active prio v with
    | false => rfl
    | true =>
      have ⟨_, hmax⟩ := (phaseWinner_eq_true_iff edge active prio v).mp hWv
      have hEvu : edge v u = true := (hG.symm u v).symm.trans hE
      have hlt : prio u < prio v := hmax u hAu hEvu
      rw [hEq] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)

theorem phaseLoser_false_of_winner {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (hW : phaseWinner edge active prio v = true) :
    phaseLoser edge active prio v = false := by
  cases hL : phaseLoser edge active prio v with
  | false => rfl
  | true =>
    have ⟨_, u, hEvu, hWu⟩ := (phaseLoser_eq_true_iff edge active prio v).mp hL
    have hno : edge v u = false := phaseWinner_independent hG active prio v u hW hWu
    rw [hEvu] at hno
    exact Bool.noConfusion hno

theorem phaseWinner_false_of_loser {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {active : Fin n → Bool} {prio : Fin n → Priority n} {v : Fin n}
    (hL : phaseLoser edge active prio v = true) :
    phaseWinner edge active prio v = false := by
  cases hW : phaseWinner edge active prio v with
  | false => rfl
  | true =>
    have hLf := phaseLoser_false_of_winner hG hW
    rw [hL] at hLf
    exact Bool.noConfusion hLf

/-- Winners cannot border survivors: any active neighbor of a winner becomes a loser. -/
theorem winner_not_adjacent_survivor {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {active : Fin n → Bool} {prio : Fin n → Priority n} {w s : Fin n}
    (hW : phaseWinner edge active prio w = true)
    (hS : nextActive edge active prio s = true) :
    edge w s = false := by
  cases hE : edge w s with
  | false => rfl
  | true =>
    have ⟨hAs, _, hLs⟩ := (nextActive_eq_true_iff edge active prio s).mp hS
    have hEsw : edge s w = true := (hG.symm w s).symm.trans hE
    have hLtrue : phaseLoser edge active prio s = true :=
      (phaseLoser_eq_true_iff edge active prio s).mpr ⟨hAs, w, hEsw, hW⟩
    rw [hLs] at hLtrue
    exact Bool.noConfusion hLtrue

theorem remainingEdge_nextActive_eq_true_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n) (u v : Fin n) :
    remainingEdge edge (nextActive edge active prio) u v = true ↔
      remainingEdge edge active u v = true ∧
      phaseWinner edge active prio u = false ∧
      phaseLoser edge active prio u = false ∧
      phaseWinner edge active prio v = false ∧
      phaseLoser edge active prio v = false := by
  rw [remainingEdge_eq_true_iff, remainingEdge_eq_true_iff,
    nextActive_eq_true_iff, nextActive_eq_true_iff]
  exact ⟨fun ⟨⟨hAu, hWu, hLu⟩, ⟨hAv, hWv, hLv⟩, hE⟩ => ⟨⟨hAu, hAv, hE⟩, hWu, hLu, hWv, hLv⟩,
         fun ⟨⟨hAu, hAv, hE⟩, hWu, hLu, hWv, hLv⟩ => ⟨⟨hAu, hWu, hLu⟩, ⟨hAv, hWv, hLv⟩, hE⟩⟩

/-- Once the remaining induced graph has no edges, every active vertex wins immediately in the
next phase, leaving no active vertices. -/
theorem remainingEdge_empty_finishes {n : Nat} (edge : Fin n → Fin n → Bool)
    (active : Fin n → Bool) (prio : Fin n → Priority n)
    (hEmpty : ∀ u v : Fin n, remainingEdge edge active u v = false) :
    ∀ v : Fin n, nextActive edge active prio v = false := by
  intro v
  cases hAv : active v with
  | false =>
    unfold nextActive
    rw [hAv]
    rfl
  | true =>
    have hW : phaseWinner edge active prio v = true := by
      rw [phaseWinner_eq_true_iff_remainingEdge]
      refine ⟨hAv, fun u hrem => ?_⟩
      rw [hEmpty v u] at hrem
      exact Bool.noConfusion hrem
    unfold nextActive
    rw [hAv, hW]
    rfl

/-! ## Multi-Phase Abstract Specification and Invariants -/

/-- Abstract phase-boundary state: active vertex mask and emitted decisions. -/
structure PhaseSpec (n : Nat) where
  active : Fin n → Bool
  dec : Fin n → Option Bool

def initSpec (n : Nat) : PhaseSpec n where
  active := fun _ => true
  dec := fun _ => none

def stepSpec {n : Nat} (edge : Fin n → Fin n → Bool)
    (prio : Fin n → Priority n) (spec : PhaseSpec n) : PhaseSpec n where
  active := nextActive edge spec.active prio
  dec := nextDecision edge spec.active prio spec.dec

def phaseSpec {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) : Nat → PhaseSpec n
  | 0 => initSpec n
  | k + 1 => stepSpec edge (tape (3 * k)) (phaseSpec edge tape k)

/-- Active vertex mask at phase boundary `k` (time `3 * k`). -/
def activeAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) (k : Nat) : Fin n → Bool :=
  (phaseSpec edge tape k).active

/-- Abstract emitted decisions at phase boundary `k` (time `3 * k`). -/
def specDecisionAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) (k : Nat) :
    Fin n → Option Bool :=
  (phaseSpec edge tape k).dec

/-- Strict local maxima on the active induced graph for phase `k`'s round-1 tape slice. -/
def winnersAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) (k : Nat) : Fin n → Bool :=
  phaseWinner edge (activeAt edge tape k) (tape (3 * k))

/-- Active neighbors of `winnersAt` in phase `k`. -/
def losersAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) (k : Nat) : Fin n → Bool :=
  phaseLoser edge (activeAt edge tape k) (tape (3 * k))

/-- Remaining active induced graph at phase boundary `k`. -/
def remainingEdgeAt {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n)
    (k : Nat) (u v : Fin n) : Bool :=
  remainingEdge edge (activeAt edge tape k) u v

/-- Inductive MIS safety invariant on an abstract phase-boundary state. -/
structure PhaseInvariant {n : Nat} (edge : Fin n → Fin n → Bool) (spec : PhaseSpec n) : Prop where
  dec_none_iff_active : ∀ v : Fin n, spec.dec v = none ↔ spec.active v = true
  independent : ∀ u v : Fin n, spec.dec u = some true → spec.dec v = some true → edge u v = false
  no_selected_active_edge : ∀ u v : Fin n, spec.dec u = some true → spec.active v = true →
    edge u v = false
  rejected_dominated : ∀ v : Fin n, spec.dec v = some false →
    ∃ u : Fin n, edge v u = true ∧ spec.dec u = some true

theorem initSpec_invariant {n : Nat} (edge : Fin n → Fin n → Bool) :
    PhaseInvariant edge (initSpec n) where
  dec_none_iff_active _ := ⟨fun _ => rfl, fun _ => rfl⟩
  independent _ _ h := by simp [initSpec] at h
  no_selected_active_edge _ _ h := by simp [initSpec] at h
  rejected_dominated _ h := by simp [initSpec] at h

private theorem stepSpec_dec_some_true_iff {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} (hInv : PhaseInvariant edge spec) (prio : Fin n → Priority n) (v : Fin n) :
    (stepSpec edge prio spec).dec v = some true ↔
      phaseWinner edge spec.active prio v = true ∨ spec.dec v = some true := by
  change nextDecision edge spec.active prio spec.dec v = _ ↔ _
  by_cases hW : phaseWinner edge spec.active prio v = true
  · simp [nextDecision, hW]
  by_cases hL : phaseLoser edge spec.active prio v = true
  · have hNone := (hInv.dec_none_iff_active v).mpr (phaseLoser_active hL)
    simp [nextDecision, hW, hL, hNone]
  · simp [nextDecision, hW, hL]

private theorem stepSpec_dec_some_false_iff {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) {spec : PhaseSpec n} (hInv : PhaseInvariant edge spec)
    (prio : Fin n → Priority n) (v : Fin n) :
    (stepSpec edge prio spec).dec v = some false ↔
      phaseLoser edge spec.active prio v = true ∨ spec.dec v = some false := by
  change nextDecision edge spec.active prio spec.dec v = _ ↔ _
  by_cases hW : phaseWinner edge spec.active prio v = true
  · have hNone := (hInv.dec_none_iff_active v).mpr (phaseWinner_active hW)
    simp [nextDecision, hW, phaseLoser_false_of_winner hG hW, hNone]
  · by_cases hL : phaseLoser edge spec.active prio v = true <;>
      simp [nextDecision, hW, hL]

/-- One-phase preservation of `PhaseInvariant` (isolated from induction). -/
theorem stepSpec_invariant {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) {spec : PhaseSpec n}
    (hInv : PhaseInvariant edge spec) (prio : Fin n → Priority n) :
    PhaseInvariant edge (stepSpec edge prio spec) where
  dec_none_iff_active v := by
    change nextDecision edge spec.active prio spec.dec v = none ↔
      nextActive edge spec.active prio v = true
    rw [nextActive_eq_true_iff]
    cases hW : phaseWinner edge spec.active prio v <;>
      cases hL : phaseLoser edge spec.active prio v <;>
      simp [nextDecision, hW, hL, hInv.dec_none_iff_active]
  independent u v hu hv := by
    have hu' := (stepSpec_dec_some_true_iff hInv prio u).mp hu
    have hv' := (stepSpec_dec_some_true_iff hInv prio v).mp hv
    cases hu' with
    | inl hWu =>
      cases hv' with
      | inl hWv => exact phaseWinner_independent hG spec.active prio u v hWu hWv
      | inr hDv =>
        have hAu : spec.active u = true := phaseWinner_active hWu
        exact (hG.symm u v).trans (hInv.no_selected_active_edge v u hDv hAu)
    | inr hDu =>
      cases hv' with
      | inl hWv =>
        have hAv : spec.active v = true := phaseWinner_active hWv
        exact hInv.no_selected_active_edge u v hDu hAv
      | inr hDv => exact hInv.independent u v hDu hDv
  no_selected_active_edge u v hu hNext := by
    have hu' := (stepSpec_dec_some_true_iff hInv prio u).mp hu
    cases hu' with
    | inl hWu => exact winner_not_adjacent_survivor hG hWu hNext
    | inr hDu =>
      have hAv : spec.active v = true := ((nextActive_eq_true_iff edge spec.active prio v).mp hNext).1
      exact hInv.no_selected_active_edge u v hDu hAv
  rejected_dominated v hv := by
    have hv' := (stepSpec_dec_some_false_iff hG hInv prio v).mp hv
    cases hv' with
    | inl hLv =>
      have ⟨_, u, hEvu, hWu⟩ := (phaseLoser_eq_true_iff edge spec.active prio v).mp hLv
      exact ⟨u, hEvu, (stepSpec_dec_some_true_iff hInv prio u).mpr (Or.inl hWu)⟩
    | inr hDv =>
      have ⟨u, hEvu, hDu⟩ := hInv.rejected_dominated v hDv
      exact ⟨u, hEvu, (stepSpec_dec_some_true_iff hInv prio u).mpr (Or.inr hDu)⟩

theorem phaseSpec_invariant {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) :
    PhaseInvariant edge (phaseSpec edge tape k) := by
  induction k with
  | zero => exact initSpec_invariant edge
  | succ k ih => exact stepSpec_invariant hG ih (tape (3 * k))

/-! ## Isolated Three-Round One-Phase Refinement -/

/-- One three-round phase applied to an actual configuration `cfg` using tape slices `e1, e2, e3`. -/
def phaseStep {n : Nat} (edge : Fin n → Fin n → Bool)
    (e1 e2 e3 : Fin n → Priority n) (cfg : Fin n → LocalState n) : Fin n → LocalState n :=
  round (protocol edge) e3 (round (protocol edge) e2 (round (protocol edge) e1 cfg))

/-- Boundary refinement invariant relating an actual configuration `cfg` to `spec : PhaseSpec n`. -/
def BoundaryMatches {n : Nat} (edge : Fin n → Fin n → Bool)
    (spec : PhaseSpec n) (cfg : Fin n → LocalState n) : Prop :=
  ∀ v : Fin n,
    (spec.active v = true →
      (cfg v).status = .activeR1 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg v).ports u = (spec.active u && edge v u)) ∧
    (spec.active v = false →
      ∃ d : Bool, (cfg v).status = .stopped d ∧ spec.dec v = some d)

/-- Intermediate invariant after Round 1 (before Round 2). -/
def AfterRound1Matches {n : Nat} (edge : Fin n → Fin n → Bool)
    (spec : PhaseSpec n) (e1 : Fin n → Priority n) (cfg1 : Fin n → LocalState n) : Prop :=
  ∀ v : Fin n,
    (phaseWinner edge spec.active e1 v = true →
      (cfg1 v).status = .winnerR2 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg1 v).ports u = (spec.active u && edge v u)) ∧
    (spec.active v = true → phaseWinner edge spec.active e1 v = false →
      (cfg1 v).status = .undecidedR2 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg1 v).ports u = (spec.active u && edge v u)) ∧
    (spec.active v = false →
      ∃ d : Bool, (cfg1 v).status = .stopped d ∧ spec.dec v = some d)

/-- Intermediate invariant after Round 2 (before Round 3). -/
def AfterRound2Matches {n : Nat} (edge : Fin n → Fin n → Bool)
    (spec : PhaseSpec n) (e1 : Fin n → Priority n) (cfg2 : Fin n → LocalState n) : Prop :=
  ∀ v : Fin n,
    (phaseWinner edge spec.active e1 v = true →
      (cfg2 v).status = .winnerR3 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg2 v).ports u = (spec.active u && edge v u)) ∧
    (phaseLoser edge spec.active e1 v = true →
      (cfg2 v).status = .loserR3 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg2 v).ports u = (spec.active u && edge v u)) ∧
    (nextActive edge spec.active e1 v = true →
      (cfg2 v).status = .survivorR3 ∧
      spec.dec v = none ∧
      ∀ u : Fin n, (cfg2 v).ports u = (spec.active u && edge v u)) ∧
    (spec.active v = false →
      ∃ d : Bool, (cfg2 v).status = .stopped d ∧ spec.dec v = some d)

theorem boundaryMatches_observe_eq {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg) (v : Fin n) :
    (protocol edge).observe v (cfg v) = spec.dec v := by
  cases hAv : spec.active v with
  | true =>
    have ⟨hst, hdec, _⟩ := (hM v).1 hAv
    change lubyObserve v (cfg v) = spec.dec v
    unfold lubyObserve
    rw [hst, hdec]
  | false =>
    have ⟨d, hst, hdec⟩ := (hM v).2 hAv
    change lubyObserve v (cfg v) = spec.dec v
    unfold lubyObserve
    rw [hst, hdec]

theorem afterRound1_observe_eq {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg1 : Fin n → LocalState n}
    (hR1 : AfterRound1Matches edge spec e1 cfg1) (v : Fin n) :
    (protocol edge).observe v (cfg1 v) = spec.dec v := by
  cases hAv : spec.active v with
  | false =>
    have ⟨d, hst, hdec⟩ := (hR1 v).2.2 hAv
    change lubyObserve v (cfg1 v) = spec.dec v
    unfold lubyObserve
    rw [hst, hdec]
  | true =>
    cases hWv : phaseWinner edge spec.active e1 v with
    | true =>
      have ⟨hst, hdec, _⟩ := (hR1 v).1 hWv
      change lubyObserve v (cfg1 v) = spec.dec v
      unfold lubyObserve
      rw [hst, hdec]
    | false =>
      have ⟨hst, hdec, _⟩ := (hR1 v).2.1 hAv hWv
      change lubyObserve v (cfg1 v) = spec.dec v
      unfold lubyObserve
      rw [hst, hdec]

theorem afterRound2_observe_eq {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg2 : Fin n → LocalState n}
    (hR2 : AfterRound2Matches edge spec e1 cfg2) (v : Fin n) :
    (protocol edge).observe v (cfg2 v) = spec.dec v := by
  cases hAv : spec.active v with
  | false =>
    have ⟨d, hst, hdec⟩ := (hR2 v).2.2.2 hAv
    change lubyObserve v (cfg2 v) = spec.dec v
    unfold lubyObserve
    rw [hst, hdec]
  | true =>
    cases hWv : phaseWinner edge spec.active e1 v with
    | true =>
      have ⟨hst, hdec, _⟩ := (hR2 v).1 hWv
      change lubyObserve v (cfg2 v) = spec.dec v
      unfold lubyObserve
      rw [hst, hdec]
    | false =>
      cases hLv : phaseLoser edge spec.active e1 v with
      | true =>
        have ⟨hst, hdec, _⟩ := (hR2 v).2.1 hLv
        change lubyObserve v (cfg2 v) = spec.dec v
        unfold lubyObserve
        rw [hst, hdec]
      | false =>
        have hNext : nextActive edge spec.active e1 v = true :=
          (nextActive_eq_true_iff edge spec.active e1 v).mpr ⟨hAv, hWv, hLv⟩
        have ⟨hst, hdec, _⟩ := (hR2 v).2.2.1 hNext
        change lubyObserve v (cfg2 v) = spec.dec v
        unfold lubyObserve
        rw [hst, hdec]

/-- Round 1 deliveries: active vertices deliver their sampled priorities across active edges. -/
theorem round1_delivery {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg) (e1 : Fin n → Priority n) (u v : Fin n) :
    delivery (protocol edge) e1 cfg u v =
      if spec.active u && spec.active v && edge u v then
        some (Message.priority (e1 u))
      else
        none := by
  change (if edge u v then lubySend u (lubyPrepare u (cfg u) (e1 u)) v else none) = _
  cases hAu : spec.active u with
  | false =>
    have ⟨d, hst, _⟩ := (hM u).2 hAu
    rw [lubyPrepare_stopped u (cfg u) (e1 u) d hst, lubySend_stopped u (cfg u) v d hst]
    cases edge u v <;> rfl
  | true =>
    have ⟨hst, _, hports⟩ := (hM u).1 hAu
    rw [lubyPrepare_activeR1 u (cfg u) (e1 u) hst]
    rw [lubySend_sampledR1 u { cfg u with status := .sampledR1 (e1 u) } (e1 u) v rfl]
    change (if edge u v then (if (cfg u).ports v then some (Message.priority (e1 u)) else none) else none) = _
    rw [hports v]
    cases spec.active v <;> cases edge u v <;> rfl

private theorem round1_beatsPort {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg) (e1 : Fin n → Priority n)
    {v : Fin n} (hAv : spec.active v = true) (u : Fin n) :
    beatsPort (cfg v).ports (e1 v) (fun w => delivery (protocol edge) e1 cfg w v) u = true ↔
      (spec.active u = true → edge v u = true → e1 u < e1 v) := by
  have ⟨_, _, hports⟩ := (hM v).1 hAv
  unfold beatsPort
  rw [hports u]
  cases hAu : spec.active u with
  | false =>
    exact ⟨fun _ h => Bool.noConfusion h, fun _ => rfl⟩
  | true =>
    cases hEvu : edge v u with
    | false =>
      exact ⟨fun _ _ h => Bool.noConfusion h, fun _ => rfl⟩
    | true =>
      have hEuv : edge u v = true := (hG.symm v u).symm.trans hEvu
      have hdel : delivery (protocol edge) e1 cfg u v = some (Message.priority (e1 u)) := by
        rw [round1_delivery hM e1 u v, hAu, hAv, hEuv]
        rfl
      dsimp only
      rw [hdel]
      change decide (e1 u < e1 v) = true ↔ (true = true → true = true → e1 u < e1 v)
      rw [decide_true_iff]
      exact ⟨fun h _ _ => h, fun h => h rfl rfl⟩

private theorem round1_isRound1Winner {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg) (e1 : Fin n → Priority n)
    {v : Fin n} (hAv : spec.active v = true) :
    isRound1Winner (cfg v).ports (e1 v) (fun w => delivery (protocol edge) e1 cfg w v) =
      phaseWinner edge spec.active e1 v := by
  apply bool_eq_of_iff
  unfold isRound1Winner
  rw [decide_true_iff, phaseWinner_eq_true_iff]
  constructor
  · intro hall
    refine ⟨hAv, fun u hAu hEvu => ?_⟩
    exact (round1_beatsPort hG hM e1 hAv u).mp (hall u) hAu hEvu
  · intro ⟨_, hmax⟩ u
    exact (round1_beatsPort hG hM e1 hAv u).mpr (hmax u)

/-- Round 1 refinement: winners are exactly `phaseWinner edge spec.active e1`. -/
theorem round1_refines {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg) (e1 : Fin n → Priority n) :
    AfterRound1Matches edge spec e1 (round (protocol edge) e1 cfg) := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro hWv
    have hAv : spec.active v = true := phaseWinner_active hWv
    have ⟨hst, hdec, hports⟩ := (hM v).1 hAv
    have hprep : prepared (protocol edge) e1 cfg v = { cfg v with status := .sampledR1 (e1 v) } :=
      lubyPrepare_activeR1 v (cfg v) (e1 v) hst
    have hstep : round (protocol edge) e1 cfg v = { cfg v with status := .winnerR2 } := by
      change lubyUpdate v (prepared (protocol edge) e1 cfg v)
        (fun u => delivery (protocol edge) e1 cfg u v) = _
      rw [hprep]
      rw [lubyUpdate_sampledR1 v { cfg v with status := .sampledR1 (e1 v) } (e1 v) _ rfl]
      change (if isRound1Winner (cfg v).ports (e1 v) (fun u => delivery (protocol edge) e1 cfg u v)
        then { cfg v with status := .winnerR2 } else { cfg v with status := .undecidedR2 }) = _
      rw [round1_isRound1Winner hG hM e1 hAv, hWv]
      rfl
    rw [hstep]
    exact ⟨rfl, hdec, hports⟩
  · intro hAv hWv
    have ⟨hst, hdec, hports⟩ := (hM v).1 hAv
    have hprep : prepared (protocol edge) e1 cfg v = { cfg v with status := .sampledR1 (e1 v) } :=
      lubyPrepare_activeR1 v (cfg v) (e1 v) hst
    have hstep : round (protocol edge) e1 cfg v = { cfg v with status := .undecidedR2 } := by
      change lubyUpdate v (prepared (protocol edge) e1 cfg v)
        (fun u => delivery (protocol edge) e1 cfg u v) = _
      rw [hprep]
      rw [lubyUpdate_sampledR1 v { cfg v with status := .sampledR1 (e1 v) } (e1 v) _ rfl]
      change (if isRound1Winner (cfg v).ports (e1 v) (fun u => delivery (protocol edge) e1 cfg u v)
        then { cfg v with status := .winnerR2 } else { cfg v with status := .undecidedR2 }) = _
      rw [round1_isRound1Winner hG hM e1 hAv, hWv]
      rfl
    rw [hstep]
    exact ⟨rfl, hdec, hports⟩
  · intro hAv
    have ⟨d, hst, hdec⟩ := (hM v).2 hAv
    have hstep : round (protocol edge) e1 cfg v = cfg v :=
      stopped_step_eq edge e1 cfg v d hst
    rw [hstep]
    exact ⟨d, hst, hdec⟩

private theorem round2_prepared {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg1 : Fin n → LocalState n}
    (hR1 : AfterRound1Matches edge spec e1 cfg1) (e2 : Fin n → Priority n) (v : Fin n) :
    prepared (protocol edge) e2 cfg1 v = cfg1 v := by
  cases hAv : spec.active v with
  | false =>
    have ⟨d, hst, _⟩ := (hR1 v).2.2 hAv
    exact lubyPrepare_stopped v (cfg1 v) (e2 v) d hst
  | true =>
    cases hWv : phaseWinner edge spec.active e1 v with
    | true =>
      have ⟨hst, _, _⟩ := (hR1 v).1 hWv
      exact lubyPrepare_winnerR2 v (cfg1 v) (e2 v) hst
    | false =>
      have ⟨hst, _, _⟩ := (hR1 v).2.1 hAv hWv
      exact lubyPrepare_undecidedR2 v (cfg1 v) (e2 v) hst

/-- Round 2 deliveries: winners deliver `.winner` notifications to active neighbors. -/
theorem round2_delivery {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg1 : Fin n → LocalState n}
    (hR1 : AfterRound1Matches edge spec e1 cfg1) (e2 : Fin n → Priority n) (u v : Fin n) :
    delivery (protocol edge) e2 cfg1 u v =
      if phaseWinner edge spec.active e1 u && spec.active v && edge u v then
        some .winner
      else
        none := by
  change (if edge u v then lubySend u (prepared (protocol edge) e2 cfg1 u) v else none) = _
  rw [round2_prepared hR1 e2 u]
  cases hAu : spec.active u with
  | false =>
    have hWu : phaseWinner edge spec.active e1 u = false := phaseWinner_false_of_inactive hAu
    have ⟨d, hst, _⟩ := (hR1 u).2.2 hAu
    rw [hWu, lubySend_stopped u (cfg1 u) v d hst]
    cases edge u v <;> rfl
  | true =>
    cases hWu : phaseWinner edge spec.active e1 u with
    | false =>
      have ⟨hst, _, _⟩ := (hR1 u).2.1 hAu hWu
      rw [lubySend_undecidedR2 u (cfg1 u) v hst]
      cases edge u v <;> rfl
    | true =>
      have ⟨hst, _, hports⟩ := (hR1 u).1 hWu
      rw [lubySend_winnerR2 u (cfg1 u) v hst, hports v]
      cases spec.active v <;> cases edge u v <;> rfl

private theorem round2_heardWinner {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {e1 e2 : Fin n → Priority n} {cfg1 : Fin n → LocalState n}
    (hR1 : AfterRound1Matches edge spec e1 cfg1)
    {v : Fin n} (hAv : spec.active v = true) (hWv : phaseWinner edge spec.active e1 v = false) :
    heardWinner (cfg1 v).ports (fun u => delivery (protocol edge) e2 cfg1 u v) =
      phaseLoser edge spec.active e1 v := by
  have ⟨_, _, hports⟩ := (hR1 v).2.1 hAv hWv
  apply bool_eq_of_iff
  rw [heardWinner_eq_true_iff, phaseLoser_eq_true_iff]
  constructor
  · intro ⟨u, _, hdel⟩
    rw [round2_delivery hR1 e2 u v] at hdel
    cases hcond : phaseWinner edge spec.active e1 u && spec.active v && edge u v with
    | false =>
      rw [hcond] at hdel
      simp at hdel
    | true =>
      have ⟨h1, hEuv⟩ := (and_eq_true_iff _ _).mp hcond
      have ⟨hWu, _⟩ := (and_eq_true_iff _ _).mp h1
      have hEvu : edge v u = true := (hG.symm u v).symm.trans hEuv
      exact ⟨hAv, u, hEvu, hWu⟩
  · intro ⟨_, u, hEvu, hWu⟩
    have hAu : spec.active u = true := phaseWinner_active hWu
    have hEuv : edge u v = true := (hG.symm v u).symm.trans hEvu
    refine ⟨u, ?_, ?_⟩
    · rw [hports u, hAu, hEvu]
      rfl
    · rw [round2_delivery hR1 e2 u v, hWu, hAv, hEuv]
      rfl

/-- Round 2 refinement: losers are exactly `phaseLoser edge spec.active e1` and survivors
are `nextActive edge spec.active e1`. -/
theorem round2_refines {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg1 : Fin n → LocalState n}
    (hR1 : AfterRound1Matches edge spec e1 cfg1) (e2 : Fin n → Priority n) :
    AfterRound2Matches edge spec e1 (round (protocol edge) e2 cfg1) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hWv
    have ⟨hst, hdec, hports⟩ := (hR1 v).1 hWv
    have hstep : round (protocol edge) e2 cfg1 v = { cfg1 v with status := .winnerR3 } := by
      change lubyUpdate v (prepared (protocol edge) e2 cfg1 v) _ = _
      rw [round2_prepared hR1 e2 v, lubyUpdate_winnerR2 v (cfg1 v) _ hst]
    rw [hstep]
    exact ⟨rfl, hdec, hports⟩
  · intro hLv
    have hAv : spec.active v = true := phaseLoser_active hLv
    have hWv : phaseWinner edge spec.active e1 v = false := phaseWinner_false_of_loser hG hLv
    have ⟨hst, hdec, hports⟩ := (hR1 v).2.1 hAv hWv
    have hstep : round (protocol edge) e2 cfg1 v = { cfg1 v with status := .loserR3 } := by
      change lubyUpdate v (prepared (protocol edge) e2 cfg1 v) _ = _
      rw [round2_prepared hR1 e2 v, lubyUpdate_undecidedR2 v (cfg1 v) _ hst]
      rw [round2_heardWinner hG hR1 hAv hWv, hLv]
      rfl
    rw [hstep]
    exact ⟨rfl, hdec, hports⟩
  · intro hNext
    have ⟨hAv, hWv, hLv⟩ := (nextActive_eq_true_iff edge spec.active e1 v).mp hNext
    have ⟨hst, hdec, hports⟩ := (hR1 v).2.1 hAv hWv
    have hstep : round (protocol edge) e2 cfg1 v = { cfg1 v with status := .survivorR3 } := by
      change lubyUpdate v (prepared (protocol edge) e2 cfg1 v) _ = _
      rw [round2_prepared hR1 e2 v, lubyUpdate_undecidedR2 v (cfg1 v) _ hst]
      rw [round2_heardWinner hG hR1 hAv hWv, hLv]
      rfl
    rw [hstep]
    exact ⟨rfl, hdec, hports⟩
  · intro hAv
    have ⟨d, hst, hdec⟩ := (hR1 v).2.2 hAv
    have hstep : round (protocol edge) e2 cfg1 v = cfg1 v :=
      stopped_step_eq edge e2 cfg1 v d hst
    rw [hstep]
    exact ⟨d, hst, hdec⟩

/-- Port-level confirmation that winner ports cannot border survivors after Round 2. -/
theorem survivor_port_to_winner_false {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg2 : Fin n → LocalState n}
    (hR2 : AfterRound2Matches edge spec e1 cfg2)
    {w s : Fin n}
    (hW : phaseWinner edge spec.active e1 w = true)
    (hS : nextActive edge spec.active e1 s = true) :
    (cfg2 w).ports s = false ∧ (cfg2 s).ports w = false := by
  have ⟨_, _, hportsW⟩ := (hR2 w).1 hW
  have ⟨_, _, hportsS⟩ := (hR2 s).2.2.1 hS
  have hno : edge w s = false := winner_not_adjacent_survivor hG hW hS
  have hno' : edge s w = false := (hG.symm w s).symm.trans hno
  constructor
  · rw [hportsW s, hno, and_false_eq]
  · rw [hportsS w, hno', and_false_eq]

private theorem round3_prepared {n : Nat} {edge : Fin n → Fin n → Bool}
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg2 : Fin n → LocalState n}
    (hR2 : AfterRound2Matches edge spec e1 cfg2) (e3 : Fin n → Priority n) (v : Fin n) :
    prepared (protocol edge) e3 cfg2 v = cfg2 v := by
  cases hAv : spec.active v with
  | false =>
    have ⟨d, hst, _⟩ := (hR2 v).2.2.2 hAv
    exact lubyPrepare_stopped v (cfg2 v) (e3 v) d hst
  | true =>
    cases hWv : phaseWinner edge spec.active e1 v with
    | true =>
      have ⟨hst, _, _⟩ := (hR2 v).1 hWv
      exact lubyPrepare_winnerR3 v (cfg2 v) (e3 v) hst
    | false =>
      cases hLv : phaseLoser edge spec.active e1 v with
      | true =>
        have ⟨hst, _, _⟩ := (hR2 v).2.1 hLv
        exact lubyPrepare_loserR3 v (cfg2 v) (e3 v) hst
      | false =>
        have hNext : nextActive edge spec.active e1 v = true :=
          (nextActive_eq_true_iff edge spec.active e1 v).mpr ⟨hAv, hWv, hLv⟩
        have ⟨hst, _, _⟩ := (hR2 v).2.2.1 hNext
        exact lubyPrepare_survivorR3 v (cfg2 v) (e3 v) hst

/-- Round 3 deliveries: losers deliver `.loser` notifications to active neighbors. -/
theorem round3_delivery {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg2 : Fin n → LocalState n}
    (hR2 : AfterRound2Matches edge spec e1 cfg2) (e3 : Fin n → Priority n) (u v : Fin n) :
    delivery (protocol edge) e3 cfg2 u v =
      if phaseLoser edge spec.active e1 u && spec.active v && edge u v then
        some .loser
      else
        none := by
  change (if edge u v then lubySend u (prepared (protocol edge) e3 cfg2 u) v else none) = _
  rw [round3_prepared hR2 e3 u]
  cases hAu : spec.active u with
  | false =>
    have hLu : phaseLoser edge spec.active e1 u = false := phaseLoser_false_of_inactive hAu
    have ⟨d, hst, _⟩ := (hR2 u).2.2.2 hAu
    rw [hLu, lubySend_stopped u (cfg2 u) v d hst]
    cases edge u v <;> rfl
  | true =>
    cases hWu : phaseWinner edge spec.active e1 u with
    | true =>
      have hLu : phaseLoser edge spec.active e1 u = false := phaseLoser_false_of_winner hG hWu
      have ⟨hst, _, _⟩ := (hR2 u).1 hWu
      rw [hLu, lubySend_winnerR3 u (cfg2 u) v hst]
      cases edge u v <;> rfl
    | false =>
      cases hLu : phaseLoser edge spec.active e1 u with
      | false =>
        have hNext : nextActive edge spec.active e1 u = true :=
          (nextActive_eq_true_iff edge spec.active e1 u).mpr ⟨hAu, hWu, hLu⟩
        have ⟨hst, _, _⟩ := (hR2 u).2.2.1 hNext
        rw [lubySend_survivorR3 u (cfg2 u) v hst]
        cases edge u v <;> rfl
      | true =>
        have ⟨hst, _, hports⟩ := (hR2 u).2.1 hLu
        rw [lubySend_loserR3 u (cfg2 u) v hst, hports v]
        cases spec.active v <;> cases edge u v <;> rfl

/-- Round 3 refinement: winners and losers stop with `some true` / `some false`, and survivors
delete loser ports so remaining ports equal edges to next-phase active neighbors. -/
theorem round3_refines {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {e1 : Fin n → Priority n} {cfg2 : Fin n → LocalState n}
    (hR2 : AfterRound2Matches edge spec e1 cfg2) (e3 : Fin n → Priority n) :
    BoundaryMatches edge (stepSpec edge e1 spec) (round (protocol edge) e3 cfg2) := by
  intro v
  constructor
  · intro hNext
    have ⟨hAv, hWv, hLv⟩ := (nextActive_eq_true_iff edge spec.active e1 v).mp hNext
    have ⟨hst, hdec, hports⟩ := (hR2 v).2.2.1 hNext
    have hstep : round (protocol edge) e3 cfg2 v =
        { status := .activeR1
          ports := fun u =>
            (cfg2 v).ports u && decide (delivery (protocol edge) e3 cfg2 u v ≠ some .loser) } := by
      change lubyUpdate v (prepared (protocol edge) e3 cfg2 v) _ = _
      rw [round3_prepared hR2 e3 v, lubyUpdate_survivorR3 v (cfg2 v) _ hst]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep]
    · change nextDecision edge spec.active e1 spec.dec v = none
      simp [nextDecision, hWv, hLv, hdec]
    · intro u
      rw [hstep]
      change ((cfg2 v).ports u && decide
        (delivery (protocol edge) e3 cfg2 u v ≠ some Message.loser)) =
        (nextActive edge spec.active e1 u && edge v u)
      rw [hports u, round3_delivery hG hR2 e3 u v]
      unfold nextActive
      cases hAu : spec.active u with
      | false => rfl
      | true =>
        cases hEvu : edge v u with
        | false => simp
        | true =>
          have hEuv : edge u v = true := (hG.symm v u).symm.trans hEvu
          cases hWu : phaseWinner edge spec.active e1 u with
          | true =>
            have hLtrue : phaseLoser edge spec.active e1 v = true :=
              (phaseLoser_eq_true_iff edge spec.active e1 v).mpr ⟨hAv, u, hEvu, hWu⟩
            simp [hLv] at hLtrue
          | false =>
            cases phaseLoser edge spec.active e1 u <;> simp [hAv, hEuv]
  · intro hNotNext
    cases hAv : spec.active v with
    | false =>
      have ⟨d, hst, hdec⟩ := (hR2 v).2.2.2 hAv
      have hWv : phaseWinner edge spec.active e1 v = false := phaseWinner_false_of_inactive hAv
      have hLv : phaseLoser edge spec.active e1 v = false := phaseLoser_false_of_inactive hAv
      have hstep : round (protocol edge) e3 cfg2 v = cfg2 v :=
        stopped_step_eq edge e3 cfg2 v d hst
      refine ⟨d, ?_, ?_⟩
      · rw [hstep]
        exact hst
      · change nextDecision edge spec.active e1 spec.dec v = some d
        simp [nextDecision, hWv, hLv, hdec]
    | true =>
      cases hWv : phaseWinner edge spec.active e1 v with
      | true =>
        have ⟨hst, _, _⟩ := (hR2 v).1 hWv
        have hstep : round (protocol edge) e3 cfg2 v =
            { status := .stopped true, ports := fun _ => false } := by
          change lubyUpdate v (prepared (protocol edge) e3 cfg2 v) _ = _
          rw [round3_prepared hR2 e3 v, lubyUpdate_winnerR3 v (cfg2 v) _ hst]
        refine ⟨true, ?_, ?_⟩
        · rw [hstep]
        · change nextDecision edge spec.active e1 spec.dec v = some true
          simp [nextDecision, hWv]
      | false =>
        cases hLv : phaseLoser edge spec.active e1 v with
        | true =>
          have ⟨hst, _, _⟩ := (hR2 v).2.1 hLv
          have hstep : round (protocol edge) e3 cfg2 v =
              { status := .stopped false, ports := fun _ => false } := by
            change lubyUpdate v (prepared (protocol edge) e3 cfg2 v) _ = _
            rw [round3_prepared hR2 e3 v, lubyUpdate_loserR3 v (cfg2 v) _ hst]
          refine ⟨false, ?_, ?_⟩
          · rw [hstep]
          · change nextDecision edge spec.active e1 spec.dec v = some false
            simp [nextDecision, hWv, hLv]
        | false =>
          have hNextTrue : (stepSpec edge e1 spec).active v = true :=
            (nextActive_eq_true_iff edge spec.active e1 v).mpr ⟨hAv, hWv, hLv⟩
          rw [hNotNext] at hNextTrue
          exact Bool.noConfusion hNextTrue

/-- Isolated one-phase refinement: three actual synchronous rounds refine one abstract phase step
and depend only on the round-1 priority slice `e1`. -/
theorem phaseStep_refines {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge)
    {spec : PhaseSpec n} {cfg : Fin n → LocalState n}
    (hM : BoundaryMatches edge spec cfg)
    (e1 e2 e3 : Fin n → Priority n) :
    BoundaryMatches edge (stepSpec edge e1 spec) (phaseStep edge e1 e2 e3 cfg) :=
  round3_refines hG (round2_refines hG (round1_refines hG hM e1) e2) e3

/-! ## Multi-Phase Boundary Refinement by Induction -/

theorem init_matches {n : Nat} (edge : Fin n → Fin n → Bool) :
    BoundaryMatches edge (initSpec n) (exec edge (fun _ _ => ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_max_left 1 (n ^ 4))⟩) 0) := by
  intro v
  exact ⟨fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun h => Bool.noConfusion h⟩

theorem init_matches_tape {n : Nat} (edge : Fin n → Fin n → Bool) (tape : Tape n) :
    BoundaryMatches edge (initSpec n) (exec edge tape 0) := by
  intro v
  exact ⟨fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun h => Bool.noConfusion h⟩

theorem exec_three_mul_succ {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) (k : Nat) :
    exec edge tape (3 * (k + 1)) =
      phaseStep edge (tape (3 * k)) (tape (3 * k + 1)) (tape (3 * k + 2))
        (exec edge tape (3 * k)) := by
  unfold exec phaseStep
  rw [Nat.mul_succ]
  rfl

/-- Three-round phase-boundary refinement at every phase boundary `k` (time `3 * k`). -/
theorem boundary_refinement {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) :
    BoundaryMatches edge (phaseSpec edge tape k) (exec edge tape (3 * k)) := by
  induction k with
  | zero => exact init_matches_tape edge tape
  | succ k ih =>
    rw [exec_three_mul_succ]
    exact phaseStep_refines hG ih (tape (3 * k)) (tape (3 * k + 1)) (tape (3 * k + 2))

/-- At every phase boundary `k`, emitted decisions of the actual protocol match the abstract
specification. -/
theorem decision_boundary_eq_spec {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (v : Fin n) :
    decision edge tape (3 * k) v = specDecisionAt edge tape k v :=
  boundaryMatches_observe_eq (boundary_refinement hG tape k) v

/-- Decisions do not change during round 1 of a phase. -/
theorem decision_phase_const_1 {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (v : Fin n) :
    decision edge tape (3 * k + 1) v = decision edge tape (3 * k) v := by
  have hM := boundary_refinement hG tape k
  have hR1 := round1_refines hG hM (tape (3 * k))
  have h1 : decision edge tape (3 * k + 1) v = specDecisionAt edge tape k v := by
    unfold decision output
    rw [run_succ]
    exact afterRound1_observe_eq hR1 v
  exact h1.trans (decision_boundary_eq_spec hG tape k v).symm

/-- Decisions do not change during round 2 of a phase. -/
theorem decision_phase_const_2 {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (v : Fin n) :
    decision edge tape (3 * k + 2) v = decision edge tape (3 * k) v := by
  have hM := boundary_refinement hG tape k
  have hR1 := round1_refines hG hM (tape (3 * k))
  have hR2 := round2_refines hG hR1 (tape (3 * k + 1))
  have h2 : decision edge tape (3 * k + 2) v = specDecisionAt edge tape k v := by
    unfold decision output
    rw [run_succ, run_succ]
    exact afterRound2_observe_eq hR2 v
  exact h2.trans (decision_boundary_eq_spec hG tape k v).symm

/-- At any round `t`, observed decisions equal those at the enclosing phase boundary `3 * (t / 3)`. -/
theorem decision_eq_phase_boundary {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat) (v : Fin n) :
    decision edge tape t v = decision edge tape (3 * (t / 3)) v := by
  have hdiv : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
  have hlt : t % 3 < 3 := Nat.mod_lt t (Nat.zero_lt_succ 2)
  have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by
    match t % 3, hlt with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
    | m + 3, h =>
      exact False.elim (Nat.not_lt_zero m
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))
  cases hcases with
  | inl h0 =>
    rw [h0, Nat.add_zero] at hdiv
    exact congrArg (fun t => decision edge tape t v) hdiv.symm
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      rw [h1] at hdiv
      exact (congrArg (fun t => decision edge tape t v) hdiv.symm).trans
        (decision_phase_const_1 hG tape (t / 3) v)
    | inr h2 =>
      rw [h2] at hdiv
      exact (congrArg (fun t => decision edge tape t v) hdiv.symm).trans
        (decision_phase_const_2 hG tape (t / 3) v)

/-! ## `SynchronousRandom.observeRound` Trace Corollaries -/

theorem observeRound_round1_sampled_active {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) {v : Fin n}
    (hAv : activeAt edge tape k v = true) :
    (observeRound (protocol edge) (fun _ => ()) tape (3 * k)).sampled v =
      { exec edge tape (3 * k) v with status := .sampledR1 (tape (3 * k) v) } := by
  have ⟨hst, _, _⟩ := (boundary_refinement hG tape k v).1 hAv
  exact lubyPrepare_activeR1 v (exec edge tape (3 * k) v) (tape (3 * k) v) hst

theorem observeRound_round1_deliveries {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (u v : Fin n) :
    (observeRound (protocol edge) (fun _ => ()) tape (3 * k)).deliveries u v =
      if remainingEdgeAt edge tape k u v then
        some (.priority (tape (3 * k) u))
      else
        none :=
  round1_delivery (boundary_refinement hG tape k) (tape (3 * k)) u v

theorem observeRound_round2_deliveries {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (u v : Fin n) :
    (observeRound (protocol edge) (fun _ => ()) tape (3 * k + 1)).deliveries u v =
      if winnersAt edge tape k u && activeAt edge tape k v && edge u v then
        some .winner
      else
        none := by
  have hR1 := round1_refines hG (boundary_refinement hG tape k) (tape (3 * k))
  exact round2_delivery hR1 (tape (3 * k + 1)) u v

theorem observeRound_round3_deliveries {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (u v : Fin n) :
    (observeRound (protocol edge) (fun _ => ()) tape (3 * k + 2)).deliveries u v =
      if losersAt edge tape k u && activeAt edge tape k v && edge u v then
        some .loser
      else
        none := by
  have hR1 := round1_refines hG (boundary_refinement hG tape k) (tape (3 * k))
  have hR2 := round2_refines hG hR1 (tape (3 * k + 1))
  exact round3_delivery hG hR2 (tape (3 * k + 2)) u v

/-! ## Dependence on Round-1 Samples -/

/-- The abstract phase specification at boundary `k` depends only on the round-1 priority slices
`tape (3 * j)` for `j < k`. -/
theorem phaseSpec_congr_round1 {n : Nat} (edge : Fin n → Fin n → Bool)
    {tape₁ tape₂ : Tape n} {k : Nat}
    (h : ∀ j : Nat, j < k → tape₁ (3 * j) = tape₂ (3 * j)) :
    phaseSpec edge tape₁ k = phaseSpec edge tape₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepSpec edge (tape₁ (3 * k)) (phaseSpec edge tape₁ k) =
      stepSpec edge (tape₂ (3 * k)) (phaseSpec edge tape₂ k)
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem activeAt_congr_round1 {n : Nat} (edge : Fin n → Fin n → Bool)
    {tape₁ tape₂ : Tape n} {k : Nat}
    (h : ∀ j : Nat, j < k → tape₁ (3 * j) = tape₂ (3 * j)) :
    activeAt edge tape₁ k = activeAt edge tape₂ k := by
  unfold activeAt
  rw [phaseSpec_congr_round1 edge h]

theorem remainingEdgeAt_congr_round1 {n : Nat} (edge : Fin n → Fin n → Bool)
    {tape₁ tape₂ : Tape n} {k : Nat}
    (h : ∀ j : Nat, j < k → tape₁ (3 * j) = tape₂ (3 * j)) :
    remainingEdgeAt edge tape₁ k = remainingEdgeAt edge tape₂ k := by
  funext u v
  unfold remainingEdgeAt
  rw [activeAt_congr_round1 edge h]

theorem decision_boundary_congr_round1 {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) {tape₁ tape₂ : Tape n} {k : Nat}
    (h : ∀ j : Nat, j < k → tape₁ (3 * j) = tape₂ (3 * j)) (v : Fin n) :
    decision edge tape₁ (3 * k) v = decision edge tape₂ (3 * k) v := by
  rw [decision_boundary_eq_spec hG tape₁ k v, decision_boundary_eq_spec hG tape₂ k v]
  unfold specDecisionAt
  rw [phaseSpec_congr_round1 edge h]

/-! ## MIS Safety, Domination, and Maximality Theorems -/

/-- At any phase boundary `k`, retained winners (`some true`) form an independent set. -/
theorem decision_boundary_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) :
    IsIndependentSet edge (selectedAt edge tape (3 * k)) := by
  intro u v hu hv
  have hu' := (selectedAt_eq_true_iff edge tape (3 * k) u).mp hu
  have hv' := (selectedAt_eq_true_iff edge tape (3 * k) v).mp hv
  rw [decision_boundary_eq_spec hG tape k u] at hu'
  rw [decision_boundary_eq_spec hG tape k v] at hv'
  exact (phaseSpec_invariant hG tape k).independent u v hu' hv'

/-- At any round `t`, retained winners (`some true`) form an independent set. -/
theorem decision_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat) :
    IsIndependentSet edge (selectedAt edge tape t) := by
  intro u v hu hv
  have hu' := (selectedAt_eq_true_iff edge tape t u).mp hu
  have hv' := (selectedAt_eq_true_iff edge tape t v).mp hv
  rw [decision_eq_phase_boundary hG tape t u] at hu'
  rw [decision_eq_phase_boundary hG tape t v] at hv'
  exact decision_boundary_independent hG tape (t / 3) u v
    ((selectedAt_eq_true_iff _ _ _ _).mpr hu')
    ((selectedAt_eq_true_iff _ _ _ _).mpr hv')

/-- At any phase boundary `k`, each rejected node (`some false`) has an adjacent selected node. -/
theorem decision_boundary_rejected_dominated {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) (v : Fin n)
    (hrej : decision edge tape (3 * k) v = some false) :
    ∃ u : Fin n, edge v u = true ∧ decision edge tape (3 * k) u = some true := by
  rw [decision_boundary_eq_spec hG tape k v] at hrej
  have ⟨u, huv, hu⟩ := (phaseSpec_invariant hG tape k).rejected_dominated v hrej
  exact ⟨u, huv, (decision_boundary_eq_spec hG tape k u).trans hu⟩

/-- At any round `t`, each rejected node (`some false`) has an adjacent selected node. -/
theorem decision_rejected_dominated {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat) (v : Fin n)
    (hrej : decision edge tape t v = some false) :
    ∃ u : Fin n, edge v u = true ∧ decision edge tape t u = some true := by
  rw [decision_eq_phase_boundary hG tape t v] at hrej
  have ⟨u, huv, hu⟩ := decision_boundary_rejected_dominated hG tape (t / 3) v hrej
  exact ⟨u, huv, (decision_eq_phase_boundary hG tape t u).trans hu⟩

/-- If all decisions are present at phase boundary `k`, the selected output is a maximal
independent set. -/
theorem decision_boundary_maximal_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat)
    (hall : ∀ v : Fin n, (decision edge tape (3 * k) v).isSome = true) :
    IsMaximalIndependentSet edge (selectedAt edge tape (3 * k)) := by
  refine ⟨decision_boundary_independent hG tape k, fun v hnsel => ?_⟩
  cases hdec : decision edge tape (3 * k) v with
  | none =>
    have hsome := hall v
    rw [hdec] at hsome
    exact Bool.noConfusion hsome
  | some b =>
    cases b with
    | true =>
      have hsel : selectedAt edge tape (3 * k) v = true :=
        (selectedAt_eq_true_iff edge tape (3 * k) v).mpr hdec
      rw [hnsel] at hsel
      exact Bool.noConfusion hsel
    | false =>
      have ⟨u, huv, hu⟩ := decision_boundary_rejected_dominated hG tape k v hdec
      exact ⟨u, huv, (selectedAt_eq_true_iff edge tape (3 * k) u).mpr hu⟩

/-- Equivalent formulation assuming `decision edge tape (3 * k) v ≠ none` for all `v`. -/
theorem decision_boundary_maximal_independent_of_ne_none {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat)
    (hall : ∀ v : Fin n, decision edge tape (3 * k) v ≠ none) :
    IsMaximalIndependentSet edge (selectedAt edge tape (3 * k)) := by
  apply decision_boundary_maximal_independent hG tape k
  intro v
  cases h : decision edge tape (3 * k) v with
  | none => exact False.elim (hall v h)
  | some _ => rfl

/-- If all decisions are present at any round `t`, the selected output is a maximal
independent set. -/
theorem decision_maximal_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (t : Nat)
    (hall : ∀ v : Fin n, (decision edge tape t v).isSome = true) :
    IsMaximalIndependentSet edge (selectedAt edge tape t) := by
  refine ⟨decision_independent hG tape t, fun v hnsel => ?_⟩
  cases hdec : decision edge tape t v with
  | none =>
    have hsome := hall v
    rw [hdec] at hsome
    exact Bool.noConfusion hsome
  | some b =>
    cases b with
    | true =>
      have hsel : selectedAt edge tape t v = true :=
        (selectedAt_eq_true_iff edge tape t v).mpr hdec
      rw [hnsel] at hsel
      exact Bool.noConfusion hsel
    | false =>
      have ⟨u, huv, hu⟩ := decision_rejected_dominated hG tape t v hdec
      exact ⟨u, huv, (selectedAt_eq_true_iff edge tape t u).mpr hu⟩

/-- If no active edges remain at phase boundary `k`, then all vertices are decided at phase
boundary `k + 1` and form a maximal independent set. -/
theorem all_decided_of_remainingEdge_empty {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat)
    (hEmpty : ∀ u v : Fin n, remainingEdgeAt edge tape k u v = false) :
    (∀ v : Fin n, (decision edge tape (3 * (k + 1)) v).isSome = true) ∧
    IsMaximalIndependentSet edge (selectedAt edge tape (3 * (k + 1))) := by
  have hNone : ∀ v : Fin n, activeAt edge tape (k + 1) v = false :=
    remainingEdge_empty_finishes edge (activeAt edge tape k) (tape (3 * k)) hEmpty
  have hall : ∀ v : Fin n, (decision edge tape (3 * (k + 1)) v).isSome = true := by
    intro v
    rw [decision_boundary_eq_spec hG tape (k + 1) v]
    cases hdec : specDecisionAt edge tape (k + 1) v with
    | some _ => rfl
    | none =>
      have hAv : activeAt edge tape (k + 1) v = true :=
        ((phaseSpec_invariant hG tape (k + 1)).dec_none_iff_active v).mp hdec
      rw [hNone v] at hAv
      exact Bool.noConfusion hAv
  exact ⟨hall, decision_boundary_maximal_independent hG tape (k + 1) hall⟩

/-! ## Reusable Phase-Boundary Theorem for Subsequent Probability Analysis -/

/-- Reusable phase-boundary summary relating the actual `SynchronousIO` execution at boundary `3 * k`
and its transition to `3 * (k + 1)` directly to the remaining active induced graph
`remainingEdgeAt edge tape k` and round-1 priority slice `tape (3 * k)`. -/
structure PhaseBoundarySummary {n : Nat} (edge : Fin n → Fin n → Bool)
    (tape : Tape n) (k : Nat) : Prop where
  boundary_matches : BoundaryMatches edge (phaseSpec edge tape k) (exec edge tape (3 * k))
  remaining_undirectedLoopless : UndirectedLoopless (remainingEdgeAt edge tape k)
  active_ports : ∀ v u : Fin n, activeAt edge tape k v = true →
    (exec edge tape (3 * k) v).ports u = remainingEdgeAt edge tape k v u
  winners_spec : ∀ v : Fin n, winnersAt edge tape k v = true ↔
    activeAt edge tape k v = true ∧
    ∀ u : Fin n, remainingEdgeAt edge tape k v u = true → tape (3 * k) u < tape (3 * k) v
  losers_spec : ∀ v : Fin n, losersAt edge tape k v = true ↔
    ∃ u : Fin n, remainingEdgeAt edge tape k v u = true ∧ winnersAt edge tape k u = true
  next_active_spec : ∀ v : Fin n, activeAt edge tape (k + 1) v = true ↔
    activeAt edge tape k v = true ∧
    winnersAt edge tape k v = false ∧
    losersAt edge tape k v = false
  next_remaining_edge_spec : ∀ u v : Fin n, remainingEdgeAt edge tape (k + 1) u v = true ↔
    remainingEdgeAt edge tape k u v = true ∧
    winnersAt edge tape k u = false ∧
    losersAt edge tape k u = false ∧
    winnersAt edge tape k v = false ∧
    losersAt edge tape k v = false
  decision_eq_spec : ∀ v : Fin n, decision edge tape (3 * k) v = specDecisionAt edge tape k v
  decision_none_iff_active : ∀ v : Fin n,
    decision edge tape (3 * k) v = none ↔ activeAt edge tape k v = true
  next_decision_spec : ∀ v : Fin n,
    decision edge tape (3 * (k + 1)) v =
      nextDecision edge (activeAt edge tape k) (tape (3 * k)) (decision edge tape (3 * k)) v
  selected_independent : IsIndependentSet edge (selectedAt edge tape (3 * k))
  rejected_dominated : ∀ v : Fin n, decision edge tape (3 * k) v = some false →
    ∃ u : Fin n, edge v u = true ∧ decision edge tape (3 * k) u = some true

/-- Master reusable phase-boundary theorem for arbitrary tapes on any finite undirected loopless
Boolean graph. -/
theorem phase_boundary_summary {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : UndirectedLoopless edge) (tape : Tape n) (k : Nat) :
    PhaseBoundarySummary edge tape k where
  boundary_matches := boundary_refinement hG tape k
  remaining_undirectedLoopless := remainingEdge_undirectedLoopless hG (activeAt edge tape k)
  active_ports v u hAv := by
    have ⟨_, _, hports⟩ := (boundary_refinement hG tape k v).1 hAv
    rw [hports u]
    unfold remainingEdgeAt remainingEdge
    rw [hAv]
    rfl
  winners_spec v :=
    phaseWinner_eq_true_iff_remainingEdge edge (activeAt edge tape k) (tape (3 * k)) v
  losers_spec v :=
    phaseLoser_eq_true_iff_remainingEdge edge (activeAt edge tape k) (tape (3 * k)) v
  next_active_spec v :=
    nextActive_eq_true_iff edge (activeAt edge tape k) (tape (3 * k)) v
  next_remaining_edge_spec u v :=
    remainingEdge_nextActive_eq_true_iff edge (activeAt edge tape k) (tape (3 * k)) u v
  decision_eq_spec v := decision_boundary_eq_spec hG tape k v
  decision_none_iff_active v := by
    rw [decision_boundary_eq_spec hG tape k v]
    exact (phaseSpec_invariant hG tape k).dec_none_iff_active v
  next_decision_spec v := by
    rw [decision_boundary_eq_spec hG tape (k + 1) v]
    change nextDecision edge (activeAt edge tape k) (tape (3 * k))
      (specDecisionAt edge tape k) v =
      nextDecision edge (activeAt edge tape k) (tape (3 * k))
      (decision edge tape (3 * k)) v
    unfold nextDecision
    rw [decision_boundary_eq_spec hG tape k v]
  selected_independent := decision_boundary_independent hG tape k
  rejected_dominated := decision_boundary_rejected_dominated hG tape k

end DistributedAlgorithms.SyncLubyMIS
