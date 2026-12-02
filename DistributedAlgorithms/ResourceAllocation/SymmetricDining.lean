import DistributedAlgorithms.ResourceAllocation.Model
import DistributedAlgorithms.MutualExclusion.ReturningUsers

/-!
# Impossibility of Symmetric Dining Philosophers

Formalization of Nancy Lynch, *Distributed Algorithms* (1996), §11.2, pp. 341–344,
Theorem 11.2: for `n ≥ 2`, no symmetric deterministic or relational nonrandom
protocol under the §11.1.4 restricted shared-memory architecture solves the Dining
Philosophers resource-allocation problem `needsExclusion (dpNeeds n)`.
-/

namespace DistributedAlgorithms.ResourceAllocation

open IOA SharedMemory.LocalReplay
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable At Emits ProcessTasks tasks tasks_process)

/-! ### 1. Ring Geometry and Relative Fork Ports -/

/-- Relative fork port names visible to a symmetric dining philosopher. -/
inductive ForkSide where
  | right
  | left
  deriving DecidableEq

/-- Cyclic predecessor on a ring of `n` users/forks (`i - 1 mod n`). -/
def ringPred {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem ringPred_ringSucc {n : Nat} (i : Fin n) : ringPred (ringSucc i) = i := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [ringPred, ringSucc]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + n - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

theorem ringSucc_ringPred {n : Nat} (i : Fin n) : ringSucc (ringPred i) = i := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [ringPred, ringSucc]
  by_cases h : i.val = 0
  · rw [h]
    have h1 : 0 + n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : 0 + n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
    have hlt : i.val - 1 < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

/-- Physical fork corresponding to philosopher `i`'s relative port `side`. -/
def forkOf {n : Nat} (i : Fin n) : ForkSide → Fin n
  | .right => rightFork i
  | .left => leftFork i

/-- The unique philosopher whose relative port `side` refers to physical fork `x`. -/
def ownerOf {n : Nat} (side : ForkSide) (x : Fin n) : Fin n :=
  match side with
  | .right => x
  | .left => ringPred x

theorem forkOf_mem_dpNeeds {n : Nat} (i : Fin n) (side : ForkSide) :
    forkOf i side ∈ dpNeeds n i := by
  cases side <;> simp [forkOf, dpNeeds]

theorem ownerOf_forkOf {n : Nat} (side : ForkSide) (i : Fin n) :
    ownerOf side (forkOf i side) = i := by
  cases side with
  | right => rfl
  | left => exact ringPred_ringSucc i

theorem forkOf_ownerOf {n : Nat} (side : ForkSide) (x : Fin n) :
    forkOf (ownerOf side x) side = x := by
  cases side with
  | right => rfl
  | left => exact ringSucc_ringPred x

/-- Accesses to a fixed relative fork side are injective across philosophers. -/
theorem forkOf_injective {n : Nat} (side : ForkSide) :
    Function.Injective (fun i : Fin n => forkOf i side) := by
  intro i j h
  have := congrArg (ownerOf side) h
  simpa [ownerOf_forkOf] using this

/-! ### 2. Symmetric Relational Protocol Architecture (§11.1.4 & §11.2) -/

/-- Relative fork access operation tagged with the physical fork it targets. -/
inductive RelativeAccess (Acc : ForkSide → Type) {n : Nat} (i x : Fin n) : Type where
  | mk (side : ForkSide) (eq : forkOf i side = x) (op : Acc side)

/-- A symmetric nonrandom Dining Philosophers protocol under Lynch's §11.1.4
architecture: identical local state type, fork value type, local/port/access
relations, common admissible local start and fork initial value, and left/right
relative fork port names only. Every transition relation may be nondeterministic. -/
structure SymmetricProtocol where
  Proc : Type
  Val : Type
  Local : Type
  Access : ForkSide → Type
  Private : Type := PEmpty
  procStart : Proc → Prop
  varStart : Val → Prop
  procInit : ∃ p, procStart p
  varInit : ∃ v, varStart v
  port : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → Proc → Proc → Prop
  localStep : Local → Proc → Proc → Prop
  ready : {side : ForkSide} → Access side → Proc → Prop
  outcome : {side : ForkSide} → Access side → Proc → Val → Proc → Val → Prop
  accessTotal : ∀ {side} (a : Access side) p, ready a p → ∀ v, ∃ q w, outcome a p v q w
  procInput : ∀ (b : Request) p, ∃ q, port (d := .input) b p q

namespace SymmetricProtocol

/-- Restricted §11.1.4 shared-memory signature for `n` symmetric philosophers. -/
def restrictedSignature (P : SymmetricProtocol) (n : Nat) :
    RestrictedSignature (dpNeeds n) where
  finiteResources := inferInstance
  Value _ := P.Val
  Proc _ := P.Proc
  User _ := PUnit
  Local _ := P.Local
  Access i x _ := RelativeAccess P.Access i x
  Private _ := P.Private

/-- Underlying Chapter 9 shared-memory signature. -/
def signature (P : SymmetricProtocol) (n : Nat) : Signature n :=
  (P.restrictedSignature n).toSignature

/-- Typed access operation for philosopher `i` on relative port `side`. -/
def mkAccess (P : SymmetricProtocol) {n : Nat} (i : Fin n) (side : ForkSide)
    (a : P.Access side) : (P.signature n).Access i (forkOf i side) :=
  ⟨forkOf_mem_dpNeeds i side, .mk side rfl a⟩

/-- Chapter 10/11 machine induced by a symmetric protocol on a ring of `n`
philosophers. Every philosopher executes identical local rules on relative ports. -/
def machine (P : SymmetricProtocol) (n : Nat) : Machine (P.signature n) where
  procStart _ p := P.procStart p
  varStart _ v := P.varStart v
  userStart _ _ := True
  procInit _ := P.procInit
  varInit _ := P.varInit
  userInit _ := ⟨(), trivial⟩
  port b p q := P.port b p q
  localStep a p q := P.localStep a p q
  ready a p := match a.op with
    | .mk _ _ op => P.ready op p
  outcome a p v q w := match a.op with
    | .mk _ _ op => P.outcome op p v q w
  accessTotal a p hready v := by
    rcases a with ⟨_, ⟨_, _, op⟩⟩
    exact P.accessTotal op p hready v
  userPort _ _ _ := True
  privateStep _ _ _ := True
  procInput b p := P.procInput b p
  userInput _ _ := ⟨(), trivial⟩

/-- Every symmetric protocol machine satisfies `RestrictedAccess (dpNeeds n)`. -/
def restrictedAccess (P : SymmetricProtocol) (n : Nat) :
    RestrictedAccess (dpNeeds n) (P.machine n) where
  finiteResources := inferInstance
  varEquiv := Equiv.refl (Fin n)
  ready_mem a _ _ := a.mem

end SymmetricProtocol

/-! ### 3. Canonical Cyclic Users, Task Disablement, and Reachability -/

/-- Canonical 4-state cyclic users (`remainder → trying → critical → exit → remainder`)
with no private user transitions. -/
def dpUsers {n : Nat} (M : Signature n) : Collection M where
  User _ := Region
  region r := r
  start r := r = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal _ _ _ := False
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent h := False.elim h

theorem processTask_enabled_iff {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {s : Config U} {i : Fin n} :
    (tasks A U).Enabled (i, true) s ↔ Enabled A U s i := by
  simp [TaskPartition.Enabled, tasks, Enabled, Owned, Prod.mk.injEq]

theorem userTask_not_enabled_of_trying {n : Nat} {M : Signature n} {A : Machine M}
    {s : Config (dpUsers M)} {i : Fin n} (htry : s.2 i = .trying) :
    ¬ (tasks A (dpUsers M)).Enabled (i, false) s := by
  rintro ⟨⟨j, op⟩, t, hmem, _, hint, _⟩
  simp only [tasks, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, hop⟩
  cases op with
  | port d b =>
    cases d with
    | input =>
      rcases hint with ⟨hsrc, _⟩
      cases b <;> simp [Request.source, htry] at hsrc
    | output => simp [processOp] at hop
  | internal _ => simp [processOp] at hop
  | access _ _ => simp [processOp] at hop
  | user _ => exact hint

theorem reachable_init {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {z : Config U} (hz : (closed A U).initial z) : Reachable A U z :=
  ⟨z, [], hz, by constructor⟩

theorem reachable_step {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
    {s t : Config U} {a : Label M}
    (hr : Reachable A U s) (st : (closed A U).step s a t) :
    Reachable A U t := by
  rcases hr with ⟨z, as, hz, hex⟩
  exact ⟨z, as ++ [a], hz, hex.snoc st⟩

/-! ### 4. Arithmetic and List-Indexing Helpers -/

theorem div_mod_unique {q r n : Nat} (hr : r < n) :
    (n * q + r) / n = q ∧ (n * q + r) % n = r := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hdm : n * ((n * q + r) / n) + (n * q + r) % n = n * q + r := Nat.div_add_mod _ n
  have hmlt : (n * q + r) % n < n := Nat.mod_lt _ hn
  have hq : (n * q + r) / n = q := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (n * q + r) / n + 1 ≤ q := hlt
      have h2 : n * ((n * q + r) / n + 1) ≤ n * q := Nat.mul_le_mul_left n h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    · have h1 : q + 1 ≤ (n * q + r) / n := hgt
      have h2 : n * (q + 1) ≤ n * ((n * q + r) / n) := Nat.mul_le_mul_left n h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
  refine ⟨hq, ?_⟩
  rw [hq] at hdm
  omega

private theorem div_mod_succ_lt {d n : Nat} (h : d % n + 1 < n) :
    (d + 1) / n = d / n ∧ (d + 1) % n = d % n + 1 := by
  have hdm := Nat.div_add_mod d n
  have h1 : d + 1 = n * (d / n) + (d % n + 1) := by omega
  rw [h1]
  exact div_mod_unique h

private theorem div_mod_succ_eq {d n : Nat} (hn : 0 < n) (h : d % n + 1 = n) :
    (d + 1) / n = d / n + 1 ∧ (d + 1) % n = 0 := by
  have hdm := Nat.div_add_mod d n
  have h1 : d + 1 = n * (d / n + 1) + 0 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h1]
  exact div_mod_unique hn

private theorem sub_div_lt_of_lt_add_mul {t n m₀ : Nat}
    (hle : n ≤ t) (ht : t < n + m₀ * n) :
    (t - n) / n < m₀ := by
  by_contra hge
  have h1 : m₀ ≤ (t - n) / n := Nat.le_of_not_lt hge
  have h2 : n * m₀ ≤ n * ((t - n) / n) := Nat.mul_le_mul_left n h1
  have hdm := Nat.div_add_mod (t - n) n
  have hcomm : m₀ * n = n * m₀ := Nat.mul_comm m₀ n
  omega

private theorem lt_succ_iff_of_ne {a k : Nat} (hne : a ≠ k) : a < k + 1 ↔ a < k := by
  omega

private theorem ofList_map_range_get?_lt {α : Type} (L : Nat) (f : Nat → α)
    {k : Nat} (hk : k < L) :
    (Word.ofList ((List.range L).map f)).get? k = some (f k) := by
  simp [Word.ofList, hk]

private theorem ofList_map_range_get?_ge {α : Type} (L : Nat) (f : Nat → α)
    {k : Nat} (hk : L ≤ k) :
    (Word.ofList ((List.range L).map f)).get? k = none := by
  have hnot : ¬ k < L := Nat.not_lt.mpr hk
  simp [Word.ofList, hk, hnot]

/-! ### 5. Uniform Configurations and the All-Try Prefix -/

/-- Uniform configuration where every philosopher is at `p`, every fork holds `v`,
and every cyclic user is in region `r`. -/
def uniformConfig {n : Nat} (P : SymmetricProtocol) (p : P.Proc) (v : P.Val) (r : Region) :
    Config (dpUsers (P.signature n)) :=
  (⟨fun _ => p, fun _ => v⟩, fun _ => r)

theorem uniformConfig_initial {n : Nat} {P : SymmetricProtocol}
    {p₀ : P.Proc} {v₀ : P.Val} (hp₀ : P.procStart p₀) (hv₀ : P.varStart v₀) :
    (closed (P.machine n) (dpUsers (P.signature n))).initial
      (uniformConfig P p₀ v₀ .remainder) :=
  ⟨⟨fun _ => hp₀, fun _ => hv₀⟩, fun _ => rfl⟩

/-- Prefix state after philosophers `0, ..., k - 1` have received `tryEntry`
with common post-state `p₁`. -/
def tryPrefixState {n : Nat} (P : SymmetricProtocol) (p₀ p₁ : P.Proc) (v₀ : P.Val) (k : Nat) :
    Config (dpUsers (P.signature n)) :=
  (⟨fun j => if j.val < k then p₁ else p₀, fun _ => v₀⟩,
   fun j => if j.val < k then .trying else .remainder)

theorem tryPrefixState_zero {n : Nat} (P : SymmetricProtocol) (p₀ p₁ : P.Proc) (v₀ : P.Val) :
    tryPrefixState (n := n) P p₀ p₁ v₀ 0 = uniformConfig P p₀ v₀ .remainder := by
  apply Prod.ext
  · apply SystemState.ext
    · funext j; simp [tryPrefixState, uniformConfig] <;> rfl
    · rfl
  · funext j; simp [tryPrefixState, uniformConfig] <;> rfl

theorem tryPrefixState_full {n : Nat} (P : SymmetricProtocol) (p₀ p₁ : P.Proc) (v₀ : P.Val) :
    tryPrefixState (n := n) P p₀ p₁ v₀ n = uniformConfig P p₁ v₀ .trying := by
  apply Prod.ext
  · apply SystemState.ext
    · funext j; simp [tryPrefixState, uniformConfig, j.isLt] <;> rfl
    · rfl
  · funext j; simp [tryPrefixState, uniformConfig, j.isLt] <;> rfl

theorem tryPrefix_step {n : Nat} {P : SymmetricProtocol} {p₀ p₁ : P.Proc} {v₀ : P.Val}
    (htry : P.port (d := .input) .tryEntry p₀ p₁) {k : Nat} (hk : k < n) :
    (closed (P.machine n) (dpUsers (P.signature n))).step
      (tryPrefixState P p₀ p₁ v₀ k)
      ⟨⟨k, hk⟩, .port .input .tryEntry⟩
      (tryPrefixState P p₀ p₁ v₀ (k + 1)) := by
  refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
  · simpa [tryPrefixState, SymmetricProtocol.machine] using htry
  · intro j hne
    have hval : j.val ≠ k := fun h => hne (Fin.ext h)
    simp only [tryPrefixState, lt_succ_iff_of_ne hval]
  · simp [tryPrefixState, interaction, dpUsers, Request.source, Request.target]
  · intro j hne
    have hval : j.val ≠ k := fun h => hne (Fin.ext h)
    simp only [tryPrefixState, lt_succ_iff_of_ne hval]

theorem tryPrefix_reachable {n : Nat} {P : SymmetricProtocol} {p₀ p₁ : P.Proc} {v₀ : P.Val}
    (hp₀ : P.procStart p₀) (hv₀ : P.varStart v₀)
    (htry : P.port (d := .input) .tryEntry p₀ p₁) :
    ∀ k ≤ n, Reachable (P.machine n) (dpUsers (P.signature n)) (tryPrefixState P p₀ p₁ v₀ k)
  | 0, _ => by
    rw [tryPrefixState_zero]
    exact reachable_init (uniformConfig_initial hp₀ hv₀)
  | k + 1, hk =>
    reachable_step (tryPrefix_reachable hp₀ hv₀ htry k (by omega)) (tryPrefix_step htry (by omega))

/-! ### 6. Operational Serial Round-Robin Replay -/

/-- A single enabled locally-controlled choice from uniform trying state `(p, v)`.
Preserves full relational nondeterminism across outputs, internal steps, and
atomic relative fork accesses. -/
inductive ControlledStep (P : SymmetricProtocol) (p : P.Proc) (v : P.Val) :
    P.Proc → P.Val → Region → Type where
  | output (b : Reply) (q : P.Proc) (h : P.port (d := .output) b p q) :
      ControlledStep P p v q v b.target
  | internal (a : P.Local) (q : P.Proc) (h : P.localStep a p q) :
      ControlledStep P p v q v .trying
  | access (side : ForkSide) (a : P.Access side) (q : P.Proc) (w : P.Val)
      (hready : P.ready a p) (hout : P.outcome a p v q w) :
      ControlledStep P p v q w .trying

/-- A non-output locally-controlled choice (internal step or single relative fork
access), keeping every user in `.trying`. -/
inductive NoGrantStep (P : SymmetricProtocol) (p : P.Proc) (v : P.Val) :
    P.Proc → P.Val → Type where
  | internal (a : P.Local) (q : P.Proc) (h : P.localStep a p q) :
      NoGrantStep P p v q v
  | access (side : ForkSide) (a : P.Access side) (q : P.Proc) (w : P.Val)
      (hready : P.ready a p) (hout : P.outcome a p v q w) :
      NoGrantStep P p v q w

def NoGrantStep.toControlled {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} :
    NoGrantStep P p v q w → ControlledStep P p v q w .trying
  | .internal a q h => .internal a q h
  | .access side a q w hready hout => .access side a q w hready hout

namespace ControlledStep

def action {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') (i : Fin n) : Label (P.signature n) :=
  match c with
  | .output b _ _ => ⟨i, .port .output b⟩
  | .internal a _ _ => ⟨i, .internal a⟩
  | .access side a _ _ _ _ => ⟨i, .access (forkOf i side) (P.mkAccess i side a)⟩

theorem action_owned {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') (i : Fin n) : Owned i (c.action i) := by
  cases c <;> exact ⟨rfl, rfl⟩

def heapAt {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') (k : Nat) : Heap (ports (P.signature n)) :=
  match c with
  | .output .. => fun _ => v
  | .internal .. => fun _ => v
  | .access side _ _ _ _ _ => fun x => if (ownerOf side x).val < k then w else v

/-- Prefix configuration after philosophers `0, ..., k - 1` have executed the
common choice `c` in serial round-robin order. -/
def stateAt {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') (k : Nat) : Config (dpUsers (P.signature n)) :=
  (⟨fun j => if j.val < k then q else p, c.heapAt k⟩,
   fun j => if j.val < k then r' else .trying)

theorem stateAt_zero {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') :
    c.stateAt (n := n) 0 = uniformConfig P p v .trying := by
  apply Prod.ext
  · apply SystemState.ext
    · funext j; simp [stateAt, uniformConfig] <;> rfl
    · funext x
      cases c with
      | output _ _ _ => rfl
      | internal _ _ _ => rfl
      | access side _ _ _ _ _ => simp [stateAt, heapAt, uniformConfig] <;> rfl
  · funext j; simp [stateAt, uniformConfig] <;> rfl

theorem stateAt_full {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') :
    c.stateAt (n := n) n = uniformConfig P q w r' := by
  apply Prod.ext
  · apply SystemState.ext
    · funext j; simp [stateAt, uniformConfig, j.isLt] <;> rfl
    · funext x
      cases c with
      | output _ _ _ => rfl
      | internal _ _ _ => rfl
      | access side _ _ _ _ _ => simp [stateAt, heapAt, uniformConfig, (ownerOf side x).isLt] <;> rfl
  · funext j; simp [stateAt, uniformConfig, j.isLt] <;> rfl

/-- Operational round-robin replay: executing the same choice `c` at position
`k < n` is a legal step of the closed product `closed (P.machine n) (dpUsers _)`.
For a relative fork access on `side`, injectivity of `forkOf · side` guarantees
that fork `forkOf ⟨k, hk⟩ side` still holds `v` before philosopher `k` steps and
is the only fork modified. -/
theorem step_at {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') {k : Nat} (hk : k < n) :
    (closed (P.machine n) (dpUsers (P.signature n))).step
      (c.stateAt k) (c.action ⟨k, hk⟩) (c.stateAt (k + 1)) := by
  cases c with
  | output b q h =>
    refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine] using h
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction, dpUsers]
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
  | internal a q h =>
    refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine] using h
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction] <;> rfl
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
  | access side a q w hready hout =>
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine, SymmetricProtocol.mkAccess] using hready
    · simpa [stateAt, heapAt, action, SymmetricProtocol.machine, SymmetricProtocol.mkAccess,
        ownerOf_forkOf] using hout
    · intro y hy
      have hown : ownerOf side y ≠ ⟨k, hk⟩ := by
        intro h
        apply hy
        rw [← forkOf_ownerOf side y, h]
      have hval : (ownerOf side y).val ≠ k := fun h => hown (Fin.ext h)
      simp only [stateAt, heapAt, lt_succ_iff_of_ne hval]
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction] <;> rfl
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]

theorem reachable_round {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r')
    (hreach : Reachable (P.machine n) (dpUsers (P.signature n)) (uniformConfig P p v .trying)) :
    ∀ k ≤ n, Reachable (P.machine n) (dpUsers (P.signature n)) (c.stateAt k)
  | 0, _ => by
    rw [c.stateAt_zero]
    exact hreach
  | k + 1, hk =>
    reachable_step (c.reachable_round hreach k (by omega)) (c.step_at (by omega))

theorem reachable_full_round {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val}
    {r' : Region} (c : ControlledStep P p v q w r')
    (hreach : Reachable (P.machine n) (dpUsers (P.signature n)) (uniformConfig P p v .trying)) :
    Reachable (P.machine n) (dpUsers (P.signature n)) (uniformConfig P q w r') := by
  rw [← c.stateAt_full]
  exact c.reachable_round hreach n (Nat.le_refl n)

end ControlledStep

theorem NoGrantStep.not_grant {n : Nat} {P : SymmetricProtocol}
    {p q : P.Proc} {v w : P.Val} (c : NoGrantStep P p v q w) (i j : Fin n) :
    c.toControlled.action i ≠ ⟨j, .port .output .grant⟩ := by
  intro h
  have hij : i = j := (c.toControlled.action_owned i).1.symm.trans (congrArg Sigma.fst h)
  subst hij
  cases c <;> simp [NoGrantStep.toControlled, ControlledStep.action] at h

theorem NoGrantStep.user_eq_trying {n : Nat} {P : SymmetricProtocol}
    {p q : P.Proc} {v w : P.Val} (c : NoGrantStep P p v q w) (k : Nat) (i : Fin n) :
    (c.toControlled.stateAt (n := n) k).2 i = .trying := by
  change (if i.val < k then Region.trying else Region.trying) = .trying
  split <;> rfl

/-! ### 7. Exclusion Violation, Step Classification, and Round Iteration -/

/-- When `n ≥ 2`, a configuration in which every philosopher is critical violates
`needsExclusion (dpNeeds n)` via adjacent philosophers `0` and `ringSucc 0`. -/
theorem not_safe_of_all_critical {n : Nat} (hn : 2 ≤ n)
    {M : Signature n} {U : Collection M} {s : Config U}
    (hcrit : ∀ i : Fin n, regionAt U s i = .critical) :
    ¬ (needsExclusion (dpNeeds n)).Safe (criticalUsers U s) := by
  intro hsafe
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ringSucc i₀
  have hi₀ : i₀ ∈ criticalUsers U s := mem_criticalUsers.mpr (hcrit i₀)
  have hi₁ : i₁ ∈ criticalUsers U s := mem_criticalUsers.mpr (hcrit i₁)
  have hov : Overlap (dpNeeds n) i₀ i₁ :=
    (dp_overlap_iff_cyclicNeighbor hn i₀ i₁).mpr (.inl rfl)
  exact (needsExclusion_safe_iff _ _).mp hsafe i₀ hi₀ i₁ hi₁ hov

theorem not_enabled_of_no_step {n : Nat} {P : SymmetricProtocol} {p : P.Proc} {v : P.Val}
    (hout : ¬ ∃ b q, P.port (d := .output) b p q)
    (hng : ¬ ∃ q w, Nonempty (NoGrantStep P p v q w))
    (i : Fin n) :
    ¬ Enabled (P.machine n) (dpUsers (P.signature n)) (uniformConfig P p v .trying) i := by
  intro hen
  rw [enabled_iff_local] at hen
  obtain ⟨op, hready⟩ := hen
  cases op with
  | port d b =>
    cases d with
    | input => exact hready
    | output =>
      obtain ⟨q, hq⟩ := hready
      exact hout ⟨b, q, hq⟩
  | internal a =>
    obtain ⟨q, hq⟩ := hready
    exact hng ⟨q, v, ⟨.internal a q hq⟩⟩
  | access _ acc =>
    rcases acc with ⟨_, ⟨side, _, a⟩⟩
    obtain ⟨q, w, hacc⟩ := P.accessTotal a p hready v
    exact hng ⟨q, w, ⟨.access side a q w hready hacc⟩⟩
  | user _ => exact hready

private noncomputable def nextNoGrant (P : SymmetricProtocol) (st : P.Proc × P.Val) :
    Option (Sigma fun next : P.Proc × P.Val => NoGrantStep P st.1 st.2 next.1 next.2) := by
  classical
  exact if _ : ∃ b q, P.port (d := .output) b st.1 q then
    none
  else if hng : ∃ q w, Nonempty (NoGrantStep P st.1 st.2 q w) then
    let q := Classical.choose hng
    let hw := Classical.choose_spec hng
    let w := Classical.choose hw
    let step := Classical.choice (Classical.choose_spec hw)
    some ⟨(q, w), step⟩
  else
    none

private noncomputable def iterState (P : SymmetricProtocol) (p₁ : P.Proc) (v₀ : P.Val) :
    Nat → Option (P.Proc × P.Val)
  | 0 => some (p₁, v₀)
  | m + 1 =>
    match iterState P p₁ v₀ m with
    | none => none
    | some st => (nextNoGrant P st).map Sigma.fst

private theorem iterState_none_mono {P : SymmetricProtocol} {p₁ : P.Proc} {v₀ : P.Val}
    {m k : Nat} (h : iterState P p₁ v₀ m = none) (hle : m ≤ k) :
    iterState P p₁ v₀ k = none := by
  induction hle with
  | refl => exact h
  | step _ ih => simp [iterState, ih]

private theorem iterState_some_of_le {P : SymmetricProtocol} {p₁ : P.Proc} {v₀ : P.Val}
    {m m₀ : Nat} {st₀ : P.Proc × P.Val}
    (h : iterState P p₁ v₀ m₀ = some st₀) (hle : m ≤ m₀) :
    ∃ st, iterState P p₁ v₀ m = some st := by
  cases hm : iterState P p₁ v₀ m with
  | none =>
    have := iterState_none_mono hm hle
    rw [this] at h
    cases h
  | some st => exact ⟨st, rfl⟩

private structure RoundData (P : SymmetricProtocol) (p₁ : P.Proc) (v₀ : P.Val) (m : Nat) where
  src : P.Proc × P.Val
  dst : P.Proc × P.Val
  step : NoGrantStep P src.1 src.2 dst.1 dst.2
  hsrc : iterState P p₁ v₀ m = some src
  hdst : iterState P p₁ v₀ (m + 1) = some dst

private theorem RoundData.stateAt_zero_eq_start {n : Nat} {P : SymmetricProtocol}
    {p₁ : P.Proc} {v₀ : P.Val} (rd₀ : RoundData P p₁ v₀ 0) :
    rd₀.step.toControlled.stateAt (n := n) 0 = uniformConfig P p₁ v₀ .trying := by
  rw [ControlledStep.stateAt_zero]
  have heq : rd₀.src = (p₁, v₀) := Option.some.inj (rd₀.hsrc.symm.trans rfl)
  rw [heq]

private theorem RoundData.stateAt_full_eq_next_zero {n : Nat} {P : SymmetricProtocol}
    {p₁ : P.Proc} {v₀ : P.Val} {m : Nat}
    (rd₁ : RoundData P p₁ v₀ m) (rd₂ : RoundData P p₁ v₀ (m + 1)) :
    rd₁.step.toControlled.stateAt (n := n) n = rd₂.step.toControlled.stateAt (n := n) 0 := by
  rw [ControlledStep.stateAt_full, ControlledStep.stateAt_zero]
  have heq : rd₁.dst = rd₂.src := Option.some.inj (rd₁.hdst.symm.trans rd₂.hsrc)
  rw [heq]

private theorem RoundData.stateAt_full_eq_end {n : Nat} {P : SymmetricProtocol}
    {p₁ : P.Proc} {v₀ : P.Val} {m m₀ : Nat} {st₀ : P.Proc × P.Val}
    (hm₀ : iterState P p₁ v₀ m₀ = some st₀) (heqm : m + 1 = m₀)
    (rd : RoundData P p₁ v₀ m) :
    rd.step.toControlled.stateAt (n := n) n = uniformConfig P st₀.1 st₀.2 .trying := by
  rw [ControlledStep.stateAt_full]
  have hdst : iterState P p₁ v₀ m₀ = some rd.dst := heqm ▸ rd.hdst
  have heq : rd.dst = st₀ := Option.some.inj (hdst.symm.trans hm₀)
  rw [heq]

private theorem iterState_roundData_of_lt {P : SymmetricProtocol} {p₁ : P.Proc} {v₀ : P.Val}
    {m m₀ : Nat} {st₀ : P.Proc × P.Val}
    (h : iterState P p₁ v₀ m₀ = some st₀) (hlt : m < m₀) :
    Nonempty (RoundData P p₁ v₀ m) := by
  obtain ⟨st, hst⟩ := iterState_some_of_le h (Nat.le_of_lt hlt)
  obtain ⟨st1, hst1⟩ := iterState_some_of_le h hlt
  have hstep : (nextNoGrant P st).map Sigma.fst = some st1 := by
    simpa [iterState, hst] using hst1
  cases hng : nextNoGrant P st with
  | none => simp [hng] at hstep
  | some res =>
    rcases res with ⟨st', step⟩
    simp [hng] at hstep
    subst hstep
    exact ⟨⟨st, st', step, hst, by simp [iterState, hst, hng]⟩⟩

private theorem iterState_reachable {n : Nat} {P : SymmetricProtocol}
    {p₀ p₁ : P.Proc} {v₀ : P.Val}
    (hp₀ : P.procStart p₀) (hv₀ : P.varStart v₀)
    (htry : P.port (d := .input) .tryEntry p₀ p₁) :
    ∀ m st, iterState P p₁ v₀ m = some st →
      Reachable (P.machine n) (dpUsers (P.signature n)) (uniformConfig P st.1 st.2 .trying)
  | 0, st, h => by
    simp only [iterState, Option.some.injEq] at h
    subst h
    rw [← tryPrefixState_full P p₀ p₁ v₀]
    exact tryPrefix_reachable hp₀ hv₀ htry n (Nat.le_refl n)
  | m + 1, st, h => by
    obtain ⟨rd⟩ := iterState_roundData_of_lt h (Nat.lt_succ_self m)
    have heq : rd.dst = st := Option.some.inj (rd.hdst.symm.trans h)
    subst heq
    exact rd.step.toControlled.reachable_full_round
      (iterState_reachable hp₀ hv₀ htry m rd.src rd.hsrc)

/-! ### 8. Finite Terminal and Infinite Fair Execution Builders -/

private theorem build_finite_terminal_witness {n : Nat} (hn : 2 ≤ n) {P : SymmetricProtocol}
    {p₀ p₁ : P.Proc} {v₀ : P.Val}
    (hp₀ : P.procStart p₀) (hv₀ : P.varStart v₀)
    (htry : P.port (d := .input) .tryEntry p₀ p₁)
    {m₀ : Nat} {st₀ : P.Proc × P.Val}
    (hm₀ : iterState P p₁ v₀ m₀ = some st₀)
    (hstuck : ∀ i : Fin n,
      ¬ Enabled (P.machine n) (dpUsers (P.signature n))
        (uniformConfig P st₀.1 st₀.2 .trying) i) :
    ∃ (xs : List (Label (P.signature n) × Config (dpUsers (P.signature n))))
      (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
      r.events = Word.ofList xs ∧
      r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
      (∃ i, At r n i = .trying) ∧
      criticalAt r n = ∅ ∧
      ∀ l ≥ n, ¬ Emits r l .grant := by
  have hn0 : 0 < n := by omega
  let A := P.machine n
  let U := dpUsers (P.signature n)
  let finRound : (m : Nat) → m < m₀ → RoundData P p₁ v₀ m :=
    fun m hm => Classical.choice (iterState_roundData_of_lt hm₀ hm)
  have hfin_congr : ∀ {a b : Nat} (ha : a < m₀) (hb : b < m₀), a = b →
      ∀ k₁ k₂, k₁ = k₂ →
      (finRound a ha).step.toControlled.stateAt (n := n) k₁ =
        (finRound b hb).step.toControlled.stateAt (n := n) k₂ := by
    intro a b ha hb hab k₁ k₂ hk
    subst hab; subst hk; rfl
  let L : Nat := n + m₀ * n
  let finEvent : Nat → Label (P.signature n) × Config U := fun t =>
    if h : t < n then
      (⟨⟨t, h⟩, .port .input .tryEntry⟩, tryPrefixState P p₀ p₁ v₀ (t + 1))
    else if hm : (t - n) / n < m₀ then
      let m := (t - n) / n
      let k := (t - n) % n
      let hk : k < n := Nat.mod_lt _ hn0
      ((finRound m hm).step.toControlled.action ⟨k, hk⟩,
       (finRound m hm).step.toControlled.stateAt (k + 1))
    else
      (⟨⟨0, hn0⟩, .port .input .tryEntry⟩, uniformConfig P p₀ v₀ .remainder)
  let expectedFinState : Nat → Config U := fun t =>
    if t < n then
      tryPrefixState P p₀ p₁ v₀ t
    else if hm : (t - n) / n < m₀ then
      (finRound ((t - n) / n) hm).step.toControlled.stateAt ((t - n) % n)
    else
      uniformConfig P st₀.1 st₀.2 .trying
  let xs : List (Label (P.signature n) × Config U) := (List.range L).map finEvent
  let r : Path (Config U) (Label (P.signature n)) :=
    ⟨uniformConfig P p₀ v₀ .remainder, Word.ofList xs⟩
  have hlen : xs.length = L := by simp [xs]
  have hstate : ∀ t ≤ L, r.stateAt t = expectedFinState t := by
    intro t ht
    induction t with
    | zero =>
      simp only [Path.stateAt, r, expectedFinState, ite_eq_left hn0]
      exact (tryPrefixState_zero P p₀ p₁ v₀).symm
    | succ t _ =>
      have hltL : t < L := by omega
      have hget : r.events.get? t = some (finEvent t) :=
        ofList_map_range_get?_lt L finEvent hltL
      simp only [Path.stateAt, hget]
      by_cases hlt : t < n
      · simp only [finEvent, dite_eq_left hlt]
        by_cases hlt' : t + 1 < n
        · simp only [expectedFinState, ite_eq_left hlt']
        · have heq : t + 1 = n := by omega
          simp only [expectedFinState, heq, Nat.lt_irrefl, if_false, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
          rw [tryPrefixState_full]
          by_cases hm0 : 0 < m₀
          · simp only [dite_eq_left hm0]
            trans (finRound 0 hm0).step.toControlled.stateAt (n := n) 0
            · exact ((finRound 0 hm0).stateAt_zero_eq_start).symm
            · exact hfin_congr hm0 (by simpa using hm0) (by simp) 0 0 rfl
          · simp only [dite_eq_right hm0]
            have hm0eq : m₀ = 0 := by omega
            subst hm0eq
            have hst : (p₁, v₀) = st₀ := Option.some.inj hm₀
            exact congrArg (fun st : P.Proc × P.Val => uniformConfig (n := n) P st.1 st.2 .trying) hst
      · have hge : n ≤ t := Nat.le_of_not_lt hlt
        have hm : (t - n) / n < m₀ := sub_div_lt_of_lt_add_mul hge hltL
        have hlt' : ¬ (t + 1 < n) := by omega
        simp only [finEvent, expectedFinState, dite_eq_right hlt, dite_eq_left hm, ite_eq_right hlt']
        have hsub : t + 1 - n = (t - n) + 1 := by omega
        rw [hsub]
        by_cases hmod : (t - n) % n + 1 < n
        · obtain ⟨hd, hm'⟩ := div_mod_succ_lt hmod
          have hltm' : (t - n + 1) / n < m₀ := hd ▸ hm
          simp only [dite_eq_left hltm']
          exact hfin_congr hm hltm' hd.symm _ _ hm'.symm
        · have hmodeq : (t - n) % n + 1 = n := by
            have := Nat.mod_lt (t - n) hn0
            omega
          obtain ⟨hd, hm'⟩ := div_mod_succ_eq hn0 hmodeq
          by_cases hnext : (t - n) / n + 1 < m₀
          · have hltm' : (t - n + 1) / n < m₀ := hd ▸ hnext
            simp only [dite_eq_left hltm']
            rw [hmodeq, (finRound ((t - n) / n) hm).stateAt_full_eq_next_zero
              (finRound ((t - n) / n + 1) hnext)]
            exact hfin_congr hnext hltm' hd.symm 0 _ hm'.symm
          · have heqm : (t - n) / n + 1 = m₀ := by omega
            have hnotm' : ¬ ((t - n + 1) / n < m₀) := by omega
            simp only [dite_eq_right hnotm', hmodeq]
            exact (finRound ((t - n) / n) hm).stateAt_full_eq_end hm₀ heqm
  have hlegal : r.Legal (closed A U) := by
    intro t a s' hev
    by_cases hltL : t < L
    · have hget : r.events.get? t = some (finEvent t) :=
        ofList_map_range_get?_lt L finEvent hltL
      rw [hget, Option.some.injEq] at hev
      have ha : a = (finEvent t).1 := (congrArg Prod.fst hev).symm
      have hs' : s' = (finEvent t).2 := (congrArg Prod.snd hev).symm
      rw [ha, hs', hstate t (Nat.le_of_lt hltL)]
      by_cases hlt : t < n
      · simp only [expectedFinState, finEvent, ite_eq_left hlt, dite_eq_left hlt]
        exact tryPrefix_step htry hlt
      · have hge : n ≤ t := Nat.le_of_not_lt hlt
        have hm : (t - n) / n < m₀ := sub_div_lt_of_lt_add_mul hge hltL
        simp only [expectedFinState, finEvent, ite_eq_right hlt, dite_eq_right hlt, dite_eq_left hm]
        exact (finRound ((t - n) / n) hm).step.toControlled.step_at (Nat.mod_lt _ hn0)
    · have hget : r.events.get? t = none :=
        ofList_map_range_get?_ge L finEvent (Nat.le_of_not_lt hltL)
      rw [hget] at hev
      cases hev
  have hend : r.stateAt xs.length = uniformConfig P st₀.1 st₀.2 .trying := by
    rw [hlen, hstate L (Nat.le_refl L)]
    have hnotlt : ¬ (L < n) := by omega
    have hsub : L - n = n * m₀ + 0 := by
      have hcomm : m₀ * n = n * m₀ := Nat.mul_comm m₀ n
      omega
    have hdiv : (L - n) / n = m₀ := by
      rw [hsub]
      exact (div_mod_unique hn0).1
    have hnotm : ¬ ((L - n) / n < m₀) := by omega
    simp only [expectedFinState, ite_eq_right hnotlt, dite_eq_right hnotm]
  have hfair : r.Fair (tasks A U) := by
    rw [Path.fair_iff_of_finite r (tasks A U) (xs := xs) rfl]
    rintro ⟨i, b⟩
    rw [hend]
    cases b with
    | true =>
      rw [processTask_enabled_iff]
      exact hstuck i
    | false =>
      exact userTask_not_enabled_of_trying rfl
  have hstate_n : r.stateAt n = uniformConfig P p₁ v₀ .trying := by
    rw [hstate n (by omega)]
    have hnotlt : ¬ (n < n) := Nat.lt_irrefl n
    simp only [expectedFinState, ite_eq_right hnotlt, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
    by_cases hm0 : 0 < m₀
    · simp only [dite_eq_left hm0]
      trans (finRound 0 hm0).step.toControlled.stateAt (n := n) 0
      · exact hfin_congr (by simpa using hm0) hm0 (by simp) 0 0 rfl
      · exact (finRound 0 hm0).stateAt_zero_eq_start
    · simp only [dite_eq_right hm0]
      have hm0eq : m₀ = 0 := by omega
      subst hm0eq
      have hst : (p₁, v₀) = st₀ := Option.some.inj hm₀
      exact (congrArg (fun st : P.Proc × P.Val => uniformConfig (n := n) P st.1 st.2 .trying) hst).symm
  refine ⟨xs, r, rfl, ⟨⟨uniformConfig_initial hp₀ hv₀, hlegal⟩, hfair⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨0, hn0⟩, ?_⟩
    change (r.stateAt n).2 (⟨0, hn0⟩ : Fin n) = .trying
    rw [hstate_n]
    rfl
  · rw [criticalAt_eq_empty_iff]
    intro i
    change (r.stateAt n).2 i ≠ .critical
    rw [hstate_n]
    exact Region.noConfusion
  · intro l hl ⟨j, s', hev⟩
    by_cases hltL : l < L
    · have hget : r.events.get? l = some (finEvent l) :=
        ofList_map_range_get?_lt L finEvent hltL
      rw [hget, Option.some.injEq] at hev
      have hact : (finEvent l).1 = ⟨j, .port .output .grant⟩ := congrArg Prod.fst hev
      have hnotlt : ¬ (l < n) := by omega
      have hm : (l - n) / n < m₀ := sub_div_lt_of_lt_add_mul hl hltL
      simp only [finEvent, dite_eq_right hnotlt, dite_eq_left hm] at hact
      exact (finRound ((l - n) / n) hm).step.not_grant ⟨(l - n) % n, Nat.mod_lt _ hn0⟩ j hact
    · have hget : r.events.get? l = none :=
        ofList_map_range_get?_ge L finEvent (Nat.le_of_not_lt hltL)
      rw [hget] at hev
      cases hev

private theorem build_infinite_fair_witness {n : Nat} (hn : 2 ≤ n) {P : SymmetricProtocol}
    {p₀ p₁ : P.Proc} {v₀ : P.Val}
    (hp₀ : P.procStart p₀) (hv₀ : P.varStart v₀)
    (htry : P.port (d := .input) .tryEntry p₀ p₁)
    (hinf : ∀ m, Nonempty (RoundData P p₁ v₀ m)) :
    ∃ (v : Nat → Label (P.signature n) × Config (dpUsers (P.signature n)))
      (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
      r.events = Word.ofStream v ∧
      r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
      (∀ i, UnboundedlyOften (fun k => Owned i (v k).1)) ∧
      (∃ i, At r n i = .trying) ∧
      criticalAt r n = ∅ ∧
      ∀ l ≥ n, ¬ Emits r l .grant := by
  have hn0 : 0 < n := by omega
  let A := P.machine n
  let U := dpUsers (P.signature n)
  let infRound : (m : Nat) → RoundData P p₁ v₀ m := fun m => Classical.choice (hinf m)
  let infEvent : Nat → Label (P.signature n) × Config U := fun t =>
    if h : t < n then
      (⟨⟨t, h⟩, .port .input .tryEntry⟩, tryPrefixState P p₀ p₁ v₀ (t + 1))
    else
      let m := (t - n) / n
      let k := (t - n) % n
      let hk : k < n := Nat.mod_lt _ hn0
      ((infRound m).step.toControlled.action ⟨k, hk⟩,
       (infRound m).step.toControlled.stateAt (k + 1))
  let expectedInfState : Nat → Config U := fun t =>
    if t < n then
      tryPrefixState P p₀ p₁ v₀ t
    else
      (infRound ((t - n) / n)).step.toControlled.stateAt ((t - n) % n)
  let r : Path (Config U) (Label (P.signature n)) :=
    ⟨uniformConfig P p₀ v₀ .remainder, Word.ofStream infEvent⟩
  have hstate : ∀ t, r.stateAt t = expectedInfState t := by
    intro t
    induction t with
    | zero =>
      simp only [Path.stateAt, r, expectedInfState, ite_eq_left hn0]
      exact (tryPrefixState_zero P p₀ p₁ v₀).symm
    | succ t _ =>
      simp only [Path.stateAt, r, Word.ofStream]
      by_cases hlt : t < n
      · simp only [infEvent, dite_eq_left hlt]
        by_cases hlt' : t + 1 < n
        · simp only [expectedInfState, ite_eq_left hlt']
        · have heq : t + 1 = n := by omega
          simp only [expectedInfState, heq, Nat.lt_irrefl, if_false, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
          have hd : (n - n) / n = 0 := by simp
          rw [hd, tryPrefixState_full, (infRound 0).stateAt_zero_eq_start]
      · have hlt' : ¬ (t + 1 < n) := by omega
        simp only [infEvent, expectedInfState, dite_eq_right hlt, ite_eq_right hlt']
        have hsub : t + 1 - n = (t - n) + 1 := by omega
        rw [hsub]
        by_cases hmod : (t - n) % n + 1 < n
        · obtain ⟨hd, hm⟩ := div_mod_succ_lt hmod
          rw [hd, hm]
        · have hmodeq : (t - n) % n + 1 = n := by
            have := Nat.mod_lt (t - n) hn0
            omega
          obtain ⟨hd, hm⟩ := div_mod_succ_eq hn0 hmodeq
          rw [hd, hm, hmodeq]
          exact (infRound ((t - n) / n)).stateAt_full_eq_next_zero (infRound ((t - n) / n + 1))
  have hlegal : r.Legal (closed A U) := by
    intro t a s' hev
    simp only [r, Word.ofStream, Option.some.injEq] at hev
    have ha : a = (infEvent t).1 := (congrArg Prod.fst hev).symm
    have hs' : s' = (infEvent t).2 := (congrArg Prod.snd hev).symm
    rw [ha, hs', hstate t]
    by_cases hlt : t < n
    · simp only [expectedInfState, infEvent, ite_eq_left hlt, dite_eq_left hlt]
      exact tryPrefix_step htry hlt
    · simp only [expectedInfState, infEvent, ite_eq_right hlt, dite_eq_right hlt]
      exact (infRound ((t - n) / n)).step.toControlled.step_at (Nat.mod_lt _ hn0)
  have howned_often : ∀ i : Fin n, UnboundedlyOften (fun k => Owned i (infEvent k).1) := by
    intro i N
    let t := n + (n * N + i.val)
    have hle : N ≤ t := by
      have h1 : N ≤ n * N := by
        have := Nat.mul_le_mul_right N hn0
        simpa using this
      omega
    have hnotlt : ¬ (t < n) := by omega
    have hsub : t - n = n * N + i.val := by omega
    obtain ⟨_, hmod⟩ := div_mod_unique i.isLt (q := N)
    have hfin : (⟨(t - n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i :=
      Fin.ext (show (t - n) % n = i.val by rw [hsub, hmod])
    refine ⟨t, hle, ?_⟩
    simp only [infEvent, dite_eq_right hnotlt]
    rw [hfin]
    exact (infRound ((t - n) / n)).step.toControlled.action_owned i
  have hfair : r.Fair (tasks A U) := by
    rw [Path.fair_iff_of_infinite r (tasks A U) (v := infEvent) rfl]
    rintro ⟨i, b⟩
    cases b with
    | true =>
      left
      intro N
      obtain ⟨t, hle, hown⟩ := howned_often i N
      exact ⟨t, hle, Prod.ext hown.1 hown.2⟩
    | false =>
      right
      intro N
      let t := max N n
      have hge : n ≤ t := Nat.le_max_right N n
      have hnotlt : ¬ (t < n) := by omega
      refine ⟨t, Nat.le_max_left N n, ?_⟩
      apply userTask_not_enabled_of_trying
      rw [hstate t]
      simp only [expectedInfState, ite_eq_right hnotlt]
      exact (infRound ((t - n) / n)).step.user_eq_trying ((t - n) % n) i
  have hstate_n : r.stateAt n = uniformConfig P p₁ v₀ .trying := by
    rw [hstate n]
    have hnotlt : ¬ (n < n) := Nat.lt_irrefl n
    simp only [expectedInfState, ite_eq_right hnotlt, Nat.sub_self, Nat.zero_div, Nat.zero_mod]
    have hd : (n - n) / n = 0 := by simp
    rw [hd]
    exact (infRound 0).stateAt_zero_eq_start
  refine ⟨infEvent, r, rfl, ⟨⟨uniformConfig_initial hp₀ hv₀, hlegal⟩, hfair⟩, howned_often, ?_, ?_, ?_⟩
  · refine ⟨⟨0, hn0⟩, ?_⟩
    change (r.stateAt n).2 (⟨0, hn0⟩ : Fin n) = .trying
    rw [hstate_n]
    rfl
  · rw [criticalAt_eq_empty_iff]
    intro i
    change (r.stateAt n).2 i ≠ .critical
    rw [hstate_n]
    exact Region.noConfusion
  · intro l hl ⟨j, s', hev⟩
    simp only [r, Word.ofStream, Option.some.injEq] at hev
    have hact : (infEvent l).1 = ⟨j, .port .output .grant⟩ := congrArg Prod.fst hev
    have hnotlt : ¬ (l < n) := by omega
    simp only [infEvent, dite_eq_right hnotlt] at hact
    exact (infRound ((l - n) / n)).step.not_grant ⟨(l - n) % n, Nat.mod_lt _ hn0⟩ j hact

/-! ### 9. Main Endpoint Classification and Theorem 11.2 -/

/-- Endpoint classification for symmetric dining philosophers on a ring of `n ≥ 2`
philosophers (Lynch, *Distributed Algorithms*, §11.2, Theorem 11.2, pp. 341–344).
Without assuming `Solves`, every symmetric protocol produces at least one
explicit failure witness on canonical cyclic users `dpUsers`:
1. an ill-formed `done` output at a reachable uniform trying state,
2. a reachable uniform critical state (adjacent critical philosophers `0` and `ringSucc 0`),
3. a finite fair terminal execution with all users trying and no `grant`, or
4. an infinite fair round-robin execution scheduling every philosopher infinitely
   often with all users trying and no `grant`. -/
theorem symmetric_dining_witness {n : Nat} (hn : 2 ≤ n) (P : SymmetricProtocol) :
    ¬ WellFormed (P.machine n) (dpUsers (P.signature n)) ∨
    ¬ Exclusion (needsExclusion (dpNeeds n)) (P.machine n) (dpUsers (P.signature n)) ∨
    (∃ (xs : List (Label (P.signature n) × Config (dpUsers (P.signature n))))
       (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
       r.events = Word.ofList xs ∧
       r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
       (∃ i, At r n i = .trying) ∧
       criticalAt r n = ∅ ∧
       ∀ l ≥ n, ¬ Emits r l .grant) ∨
    (∃ (v : Nat → Label (P.signature n) × Config (dpUsers (P.signature n)))
       (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
       r.events = Word.ofStream v ∧
       r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
       (∀ i, UnboundedlyOften (fun k => Owned i (v k).1)) ∧
       (∃ i, At r n i = .trying) ∧
       criticalAt r n = ∅ ∧
       ∀ l ≥ n, ¬ Emits r l .grant) := by
  obtain ⟨p₀, hp₀⟩ := P.procInit
  obtain ⟨v₀, hv₀⟩ := P.varInit
  obtain ⟨p₁, htry⟩ := P.procInput .tryEntry p₀
  by_cases hstop : ∃ m st, iterState P p₁ v₀ m = some st ∧ nextNoGrant P st = none
  · obtain ⟨m₀, st₀, hm₀, hnone⟩ := hstop
    have hreach : Reachable (P.machine n) (dpUsers (P.signature n))
        (uniformConfig P st₀.1 st₀.2 .trying) :=
      iterState_reachable hp₀ hv₀ htry m₀ st₀ hm₀
    by_cases hout : ∃ b q, P.port (d := .output) b st₀.1 q
    · obtain ⟨b, q, hq⟩ := hout
      cases b with
      | done =>
        left
        intro hwf
        let c : ControlledStep P st₀.1 st₀.2 q st₀.2 .remainder := .output .done q hq
        have hst := c.step_at (n := n) (k := 0) (by omega)
        rw [c.stateAt_zero] at hst
        have hreg := hwf _ hreach ⟨0, by omega⟩ .done _ hst
        simp [regionAt, dpUsers, uniformConfig, Reply.source] at hreg
      | grant =>
        right; left
        intro hexcl
        let c : ControlledStep P st₀.1 st₀.2 q st₀.2 .critical := .output .grant q hq
        have hcrit_reach := c.reachable_full_round hreach
        exact not_safe_of_all_critical hn (fun _ => rfl) (hexcl _ hcrit_reach)
    · have hng : ¬ ∃ q w, Nonempty (NoGrantStep P st₀.1 st₀.2 q w) := by
        intro hng
        simp only [nextNoGrant, dite_eq_right hout, dite_eq_left hng] at hnone
        cases hnone
      right; right; left
      exact build_finite_terminal_witness hn hp₀ hv₀ htry hm₀
        (not_enabled_of_no_step hout hng)
  · have hinf_some : ∀ m, ∃ st, iterState P p₁ v₀ m = some st := by
      intro m
      induction m with
      | zero => exact ⟨(p₁, v₀), rfl⟩
      | succ m ih =>
        obtain ⟨st, hst⟩ := ih
        cases hng : nextNoGrant P st with
        | none => exact False.elim (hstop ⟨m, st, hst, hng⟩)
        | some res => exact ⟨res.1, by simp [iterState, hst, hng]⟩
    have hinf : ∀ m, Nonempty (RoundData P p₁ v₀ m) := by
      intro m
      obtain ⟨st, hst⟩ := hinf_some (m + 1)
      exact iterState_roundData_of_lt hst (Nat.lt_succ_self m)
    right; right; right
    exact build_infinite_fair_witness hn hp₀ hv₀ htry hinf

/-- **Theorem 11.2** (Lynch, *Distributed Algorithms* (1996), §11.2, pp. 341–344):
For `n ≥ 2`, every symmetric deterministic or relational nonrandom protocol under
the §11.1.4 restricted shared-memory architecture fails `ResourceAllocation.Solves`
for `needsExclusion (dpNeeds n)`. -/
theorem not_solves_symmetric_dining {n : Nat} (hn : 2 ≤ n) (P : SymmetricProtocol) :
    ¬ Solves (needsExclusion (dpNeeds n)) (P.machine n) := by
  intro sol
  rcases symmetric_dining_witness hn P with
    hwf | hexcl | ⟨_, r, _, hfair, htry, hcrit, hno⟩ | ⟨_, r, _, hfair, _, htry, hcrit, hno⟩
  · exact hwf (sol.wellFormed _)
  · exact hexcl (sol.exclusion _)
  · obtain ⟨l, hl, hem⟩ :=
      sol.entryProgress _ _ (tasks_process _ _) r hfair n htry hcrit
    exact hno l hl hem
  · obtain ⟨l, hl, hem⟩ :=
      sol.entryProgress _ _ (tasks_process _ _) r hfair n htry hcrit
    exact hno l hl hem

end DistributedAlgorithms.ResourceAllocation
