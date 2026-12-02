import DistributedAlgorithms.ByzantinePopulation
import DistributedAlgorithms.Synchronous

/-! The necessary vertex-connectivity direction of §6.5. The doubled network
is a closed reference computation, not an execution assumed to solve consensus.
The ordinary runs use the unchanged eventual, arbitrary-time correctness model.
Path-majority sufficiency, Menger, and transport simulation are separate results. -/
namespace DistributedAlgorithms.ByzantineConnectivity

open DistributedAlgorithms.ByzantineLower

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

abbrev Adjacency (n : Nat) := Fin n → Fin n → Bool

def Symmetric (E : Adjacency n) : Prop := ∀ p q, E p q = E q p

/-- Mask incoming peer ports as well as outgoing sends. Self is always local,
even when the Boolean graph has no loop at this identity. -/
def maskInbox (E : Adjacency n) (q : Fin n) (received : Fin n → Option M)
    (p : Fin n) : Option M :=
  if p = q ∨ E p q = true then received p else none

def masked (E : Adjacency n) (P : Protocol n S M) : Protocol n S M where
  init := P.init
  send p q t s := if p = q ∨ E p q = true then P.send p q t s else none
  next q t s received := P.next q t s (maskInbox E q received)
  decide := P.decide

def SolvesOn (E : Adjacency n) (P : Protocol n S M) (f : Nat) : Prop :=
  Solves (masked E P) f

/-- The inbox actually passed to the original update, after receive masking.
In particular, an arbitrary faulty transcript at a nonedge is ignored. -/
def networkInbox (E : Adjacency n) (P : Protocol n S M) (r : Run n M)
    (t : Nat) (s : Fin n → S) (q p : Fin n) : Option M :=
  if p = q then P.send q q t (s q)
  else if E p q then
    if r.good p then P.send p q t (s p) else r.faultyWire t p q
  else none

theorem masked_inbox (E : Adjacency n) (P : Protocol n S M) (r : Run n M)
    (t : Nat) (s : Fin n → S) (q : Fin n) :
    maskInbox E q (inbox (masked E P) r t s q) = networkInbox E P r t s q := by
  funext p
  by_cases self : p = q
  · subst p; simp [maskInbox, inbox, masked, networkInbox]
  · cases edge : E p q <;> cases good : r.good p <;>
      simp [maskInbox, inbox, masked, networkInbox, self, edge, good]

@[simp] theorem networkInbox_self (E : Adjacency n) (P : Protocol n S M)
    (r : Run n M) (t : Nat) (s : Fin n → S) (q : Fin n) :
    networkInbox E P r t s q q = P.send q q t (s q) := by simp [networkInbox]

theorem networkInbox_nonedge (E : Adjacency n) (P : Protocol n S M)
    (r : Run n M) (t : Nat) (s : Fin n → S) (q p : Fin n)
    (self : p ≠ q) (edge : E p q = false) :
    networkInbox E P r t s q p = none := by simp [networkInbox, self, edge]

theorem masked_state_succ (E : Adjacency n) (P : Protocol n S M)
    (r : Run n M) (t : Nat) (q : Fin n) :
    state (masked E P) r (t + 1) q =
      P.next q t (state (masked E P) r t q)
        (networkInbox E P r t (state (masked E P) r t) q) := by
  change P.next q t _ (maskInbox E q (inbox (masked E P) r t _ q)) = _
  rw [masked_inbox]

/-- Arbitrary changes to faulty transcripts on missing edges cannot affect
any state at any time, including the total recursion's faulty ghost states. -/
theorem masked_nonedge_invariant (E : Adjacency n) (P : Protocol n S M)
    (r r' : Run n M) (inputs : r.input = r'.input) (good : r.good = r'.good)
    (ports : ∀ t p q, E p q = true → r.faultyWire t p q = r'.faultyWire t p q) :
    ∀ t p, state (masked E P) r t p = state (masked E P) r' t p := by
  intro t
  induction t with
  | zero => intro p; simp [state, masked, inputs]
  | succ t ih =>
      intro q
      rw [masked_state_succ, masked_state_succ, ih q]
      congr 1
      funext p
      by_cases self : p = q
      · subst p; simp [networkInbox, ih]
      · cases edge : E p q with
        | false => simp [networkInbox, self, edge]
        | true => simp [networkInbox, self, edge, good, ih, ports t p q edge]

/-- A label function supplies four disjoint, exhaustive groups; C and D may
be empty and the groups may contain arbitrarily many identities. -/
inductive Role where
  | A | B | C | D
  deriving DecidableEq, Repr

def roleCount (label : Fin n → Role) (role : Role) : Nat :=
  (List.finRange n).countP (fun p => decide (label p = role))

structure Partition (E : Adjacency n) (label : Fin n → Role) (f : Nat) : Prop where
  A_nonempty : ∃ a, label a = .A
  B_nonempty : ∃ b, label b = .B
  no_AB : ∀ a b, label a = .A → label b = .B → E a b = false
  C_bound : roleCount label .C ≤ f
  D_bound : roleCount label .D ≤ f

/-- Only A--D ports cross copies, in both directions. -/
def crosses : Role → Role → Bool
  | .A, .D | .D, .A => true
  | _, _ => false

def sourceCopy (label : Fin n → Role) (c : Bool) (q p : Fin n) : Bool :=
  if crosses (label q) (label p) then !c else c

@[simp] theorem sourceCopy_self (label : Fin n → Role) (c : Bool) (p : Fin n) :
    sourceCopy label c p p = c := by
  unfold sourceCopy
  cases label p <;> rfl

/-- A port uses original sender, receiver, round, and selected old sender
state. Nonedges are absent, and a self send reads the local copy. -/
def referenceInbox (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role)
    (t : Nat) (s : Bool → Fin n → S) (c : Bool) (q p : Fin n) : Option M :=
  if p = q ∨ E p q = true then P.send p q t (s (sourceCopy label c q p) p) else none

def referenceState (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role) :
    Nat → Bool → Fin n → S
  | 0, c, p => P.init p c
  | t + 1, c, p => P.next p t (referenceState E P label t c p)
      (referenceInbox E P label t (referenceState E P label t) c p)

def referenceObserve (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role)
    (t : Nat) (c : Bool) (p : Fin n) : Option Bool :=
  P.decide p t (referenceState E P label t c p)

/-- The reference step is exactly the masked nominal program. Receive masking
is idempotent here since the closed reference inbox already masks all nonedges. -/
theorem reference_state_succ (E : Adjacency n) (P : Protocol n S M)
    (label : Fin n → Role) (t : Nat) (c : Bool) (q : Fin n) :
    referenceState E P label (t + 1) c q =
      (masked E P).next q t (referenceState E P label t c q)
        (fun p => (masked E P).send p q t
          (referenceState E P label t (sourceCopy label c q p) p)) := by
  change P.next q t _ _ = P.next q t _ _
  congr 1
  funext p
  by_cases edge : p = q ∨ E p q = true <;>
    simp [referenceInbox, maskInbox, masked, edge]

/-- Compositional simulation: only existing honest edges require matching
source copies; only existing faulty edges constrain the external transcript.
The conclusion is derived by induction on complete honest local states. -/
theorem local_simulation (E : Adjacency n) (P : Protocol n S M)
    (label : Fin n → Role) (r : Run n M) (copy : Fin n → Bool)
    (inputs : ∀ p, r.good p = true → r.input p = copy p)
    (neighbors : ∀ q p, r.good q = true → r.good p = true → E p q = true →
      sourceCopy label (copy q) q p = copy p)
    (ports : ∀ t q p, r.good q = true → r.good p = false → E p q = true →
      r.faultyWire t p q =
        P.send p q t (referenceState E P label t (sourceCopy label (copy q) q p) p)) :
    ∀ t p, r.good p = true →
      state (masked E P) r t p = referenceState E P label t (copy p) p := by
  intro t
  induction t with
  | zero =>
      intro p hp
      change P.init p (r.input p) = P.init p (copy p)
      rw [inputs p hp]
  | succ t ih =>
      intro q hq
      rw [masked_state_succ]
      change P.next q t _ _ = P.next q t _ _
      rw [ih q hq]
      congr 1
      funext p
      by_cases self : p = q
      · subst p
        simp [networkInbox, referenceInbox, ih q hq]
      · cases edge : E p q with
        | false => simp [networkInbox, referenceInbox, self, edge]
        | true =>
            cases good : r.good p with
            | true =>
                simp [networkInbox, referenceInbox, self, edge, good,
                  neighbors q p hq good edge, ih p good]
            | false =>
                simp [networkInbox, referenceInbox, self, edge, good, ports t q p hq good edge]

inductive Projection where
  | zero | one | seam
  deriving DecidableEq, Repr

def projectionGood (label : Fin n → Role) : Projection → Fin n → Bool
  | .zero, p | .one, p => decide (label p ≠ .D)
  | .seam, p => decide (label p ≠ .C)

def projectionCopy (label : Fin n → Role) : Projection → Fin n → Bool
  | .zero, _ => false
  | .one, _ => true
  | .seam, p => decide (label p = .A)

/-- Faulty ports replay the selected old reference state, separately for each
receiver. The reference computation is closed and independent of these runs. -/
def projectionRun (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role)
    (view : Projection) : Run n M where
  input := projectionCopy label view
  good := projectionGood label view
  faultyWire t p q := P.send p q t
    (referenceState E P label t (sourceCopy label (projectionCopy label view q) q p) p)

theorem projection_sources (E : Adjacency n) (symmetric : Symmetric E)
    (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (q p : Fin n)
    (hq : projectionGood label view q = true) (hp : projectionGood label view p = true)
    (edge : E p q = true) :
    sourceCopy label (projectionCopy label view q) q p = projectionCopy label view p := by
  have no_BA (a b : Fin n) (ha : label a = .A) (hb : label b = .B) : E b a = false :=
    (symmetric b a).trans (no_AB a b ha hb)
  cases view <;> cases lq : label q <;> cases lp : label p <;>
    simp_all [projectionGood, projectionCopy, sourceCopy, crosses]

theorem projection_state (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (t : Nat) (p : Fin n) (hp : projectionGood label view p = true) :
    state (masked E P) (projectionRun E P label view) t p =
      referenceState E P label t (projectionCopy label view p) p := by
  exact local_simulation E P label (projectionRun E P label view) (projectionCopy label view)
    (by intro _ _; rfl) (projection_sources E symmetric label no_AB view)
    (by intro _ _ _ _ _ _; rfl) t p hp

theorem projection_observe (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role)
    (no_AB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (t : Nat) (p : Fin n) (hp : projectionGood label view p = true) :
    observe (masked E P) (projectionRun E P label view) t p =
      referenceObserve E P label t (projectionCopy label view p) p := by
  unfold observe referenceObserve
  change P.decide p t _ = P.decide p t _
  rw [projection_state E P symmetric label no_AB view t p hp]

theorem projection_faultCount (E : Adjacency n) (P : Protocol n S M)
    (label : Fin n → Role) (view : Projection) :
    faultCount (projectionRun E P label view) =
      roleCount label (if view = .seam then .C else .D) := by
  cases view <;> simp [faultCount, projectionRun, projectionGood, roleCount]

/-- The four-group obstruction, with no restriction on types, methods, group
sizes, or witness times. Only the three ordinary runs are assumed correct. -/
theorem partition_obstruction (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (label : Fin n → Role) (part : Partition E label f) :
    ¬ SolvesOn E P f := by
  intro solves
  have correct (view : Projection) : Correct (masked E P) (projectionRun E P label view) := by
    apply solves
    rw [projection_faultCount]
    cases view <;> simp only [reduceCtorEq, ↓reduceIte]
    · exact part.D_bound
    · exact part.D_bound
    · exact part.C_bound
  obtain ⟨a, ha⟩ := part.A_nonempty
  obtain ⟨b, hb⟩ := part.B_nonempty
  have goodA : projectionGood label .one a = true := by simp [projectionGood, ha]
  have goodB : projectionGood label .zero b = true := by simp [projectionGood, hb]
  obtain ⟨t₀, v₀, h₀⟩ := (correct .zero).termination b goodB
  obtain ⟨t₁, v₁, h₁⟩ := (correct .one).termination a goodA
  have vzero : v₀ = false := (correct .zero).validity false (by intro _ _; rfl)
    b goodB t₀ v₀ h₀
  have vone : v₁ = true := (correct .one).validity true (by intro _ _; rfl)
    a goodA t₁ v₁ h₁
  have refZero : referenceObserve E P label t₀ false b = some false := by
    simpa [projection_observe E P symmetric label part.no_AB .zero t₀ b goodB,
      projectionCopy, vzero] using h₀
  have refOne : referenceObserve E P label t₁ true a = some true := by
    simpa [projection_observe E P symmetric label part.no_AB .one t₁ a goodA,
      projectionCopy, vone] using h₁
  have seamA : projectionGood label .seam a = true := by simp [projectionGood, ha]
  have seamB : projectionGood label .seam b = true := by simp [projectionGood, hb]
  have seamZero : observe (masked E P) (projectionRun E P label .seam) t₀ b = some false := by
    rw [projection_observe E P symmetric label part.no_AB .seam t₀ b seamB]
    simpa [projectionCopy, hb] using refZero
  have seamOne : observe (masked E P) (projectionRun E P label .seam) t₁ a = some true := by
    rw [projection_observe E P symmetric label part.no_AB .seam t₁ a seamA]
    simpa [projectionCopy, ha] using refOne
  exact Bool.false_ne_true ((correct .seam).agreement b a seamB seamA
    t₀ t₁ false true seamZero seamOne)

/-- Canonical nodup enumeration of an arbitrary Boolean vertex cut. -/
def cutMembers (cut : Fin n → Bool) : List (Fin n) := (List.finRange n).filter cut

def cutSize (cut : Fin n → Bool) : Nat := (cutMembers cut).length

def cutC (cut : Fin n → Bool) (f : Nat) : List (Fin n) := (cutMembers cut).take f
def cutD (cut : Fin n → Bool) (f : Nat) : List (Fin n) := (cutMembers cut).drop f

@[simp] theorem mem_cutMembers (cut : Fin n → Bool) (p : Fin n) :
    p ∈ cutMembers cut ↔ cut p = true := by simp [cutMembers]

theorem cutMembers_nodup (cut : Fin n → Bool) : (cutMembers cut).Nodup :=
  (List.nodup_finRange n).filter cut

theorem cut_split (cut : Fin n → Bool) (f : Nat) : cutC cut f ++ cutD cut f = cutMembers cut :=
  List.take_append_drop f (cutMembers cut)

theorem cut_split_disjoint (cut : Fin n → Bool) (f : Nat) (p : Fin n)
    (hc : p ∈ cutC cut f) (hd : p ∈ cutD cut f) : False :=
  (cutMembers_nodup cut).rel_of_mem_take_of_mem_drop hc hd rfl

theorem cutC_bound (cut : Fin n → Bool) (f : Nat) : (cutC cut f).length ≤ f :=
  List.length_take_le f (cutMembers cut)

theorem cutD_bound (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f) :
    (cutD cut f).length ≤ f := by
  simp only [cutD, List.length_drop]
  unfold cutSize at budget
  omega

theorem mem_cutD_iff (cut : Fin n → Bool) (f : Nat) (p : Fin n) :
    p ∈ cutD cut f ↔ cut p = true ∧ p ∉ cutC cut f := by
  constructor
  · intro hd
    exact ⟨(mem_cutMembers cut p).mp (List.mem_of_mem_drop hd),
      fun hc => cut_split_disjoint cut f p hc hd⟩
  · rintro ⟨hp, hc⟩
    have mem := (mem_cutMembers cut p).mpr hp
    rw [← cut_split cut f, List.mem_append] at mem
    exact mem.resolve_left hc

/-- Both endpoints must survive. Local self ports are separate from graph
reachability; the seed constructor supplies a zero-hop walk at every survivor. -/
def cutEdges (E : Adjacency n) (cut : Fin n → Bool) : Adjacency n :=
  fun p q => !cut p && !cut q && E p q

def Reachable (E : Adjacency n) (cut : Fin n → Bool) (a b : Fin n) : Prop :=
  ∃ t, Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b

theorem walk_outside (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n)
    (ha : cut a = false) {t : Nat} {b : Fin n}
    (walk : Synchronous.Walk (cutEdges E cut) (fun p => p == a) t b) : cut b = false := by
  induction walk with
  | seed b hb =>
      have eq : b = a := by simpa using hb
      simpa [eq] using ha
  | wait _ ih => exact ih
  | hop _ edge _ =>
      simp only [cutEdges, Bool.and_eq_true] at edge
      simpa using edge.1.2

theorem reachable_outside (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n)
    (ha : cut a = false) {b : Fin n} (reachable : Reachable E cut a b) : cut b = false := by
  obtain ⟨_, walk⟩ := reachable
  exact walk_outside E cut a ha walk

theorem reachable_self (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n) :
    Reachable E cut a a := ⟨0, Synchronous.Walk.seed a (by simp)⟩

theorem reachable_step (E : Adjacency n) (cut : Fin n → Bool) (a : Fin n)
    (ha : cut a = false) {p q : Fin n} (hp : Reachable E cut a p)
    (hq : cut q = false) (edge : E p q = true) : Reachable E cut a q := by
  have outside := reachable_outside E cut a ha hp
  obtain ⟨t, walk⟩ := hp
  exact ⟨t + 1, Synchronous.Walk.hop walk (by simp [cutEdges, outside, hq, edge])⟩

/-- Reachability is used classically only to choose an impossibility witness;
no decidability or finiteness condition is imposed on a protocol's types. -/
noncomputable def cutLabel (E : Adjacency n) (cut : Fin n → Bool) (f : Nat)
    (a p : Fin n) : Role := by
  classical
  exact if cut p then (if p ∈ cutC cut f then .C else .D)
    else if Reachable E cut a p then .A else .B

theorem cutLabel_A (E : Adjacency n) (cut : Fin n → Bool) (f : Nat) (a p : Fin n) :
    cutLabel E cut f a p = .A ↔ cut p = false ∧ Reachable E cut a p := by
  classical
  cases hc : cut p <;> by_cases hm : p ∈ cutC cut f <;>
    by_cases hr : Reachable E cut a p <;> simp [cutLabel, hc, hm, hr]

theorem cutLabel_B (E : Adjacency n) (cut : Fin n → Bool) (f : Nat) (a p : Fin n) :
    cutLabel E cut f a p = .B ↔ cut p = false ∧ ¬ Reachable E cut a p := by
  classical
  cases hc : cut p <;> by_cases hm : p ∈ cutC cut f <;>
    by_cases hr : Reachable E cut a p <;> simp [cutLabel, hc, hm, hr]

theorem cutLabel_C (E : Adjacency n) (cut : Fin n → Bool) (f : Nat) (a p : Fin n) :
    cutLabel E cut f a p = .C ↔ p ∈ cutC cut f := by
  classical
  have inside (hm : p ∈ cutC cut f) : cut p = true :=
    (mem_cutMembers cut p).mp (List.mem_of_mem_take hm)
  cases hc : cut p <;> by_cases hm : p ∈ cutC cut f <;>
    by_cases hr : Reachable E cut a p <;> simp_all [cutLabel]

theorem cutLabel_D (E : Adjacency n) (cut : Fin n → Bool) (f : Nat) (a p : Fin n) :
    cutLabel E cut f a p = .D ↔ p ∈ cutD cut f := by
  classical
  rw [mem_cutD_iff]
  cases hc : cut p <;> by_cases hm : p ∈ cutC cut f <;>
    by_cases hr : Reachable E cut a p <;> simp [cutLabel, hc, hm, hr]

theorem roleCount_le_list (label : Fin n → Role) (role : Role) (xs : List (Fin n))
    (cover : ∀ p, label p = role → p ∈ xs) : roleCount label role ≤ xs.length := by
  rw [roleCount, List.countP_eq_length_filter]
  have unique : ((List.finRange n).filter (fun p => decide (label p = role))).Nodup :=
    (List.nodup_finRange n).filter _
  apply unique.length_le_of_subset
  intro p hp
  exact cover p (by simpa using hp)

/-- Convert any disconnected remainder of a cut of size at most 2f into the
four groups. Prefix/suffix sizes handle both tight and slack cut budgets. -/
theorem cut_partition (E : Adjacency n) (cut : Fin n → Bool)
    (budget : cutSize cut ≤ 2 * f) (a b : Fin n) (ha : cut a = false) (hb : cut b = false)
    (apart : ¬ Reachable E cut a b) : Partition E (cutLabel E cut f a) f := by
  classical
  constructor
  · exact ⟨a, (cutLabel_A E cut f a a).mpr ⟨ha, reachable_self E cut a⟩⟩
  · exact ⟨b, (cutLabel_B E cut f a b).mpr ⟨hb, apart⟩⟩
  · intro p q hp hq
    obtain ⟨_, reachable⟩ := (cutLabel_A E cut f a p).mp hp
    obtain ⟨outside, unreachable⟩ := (cutLabel_B E cut f a q).mp hq
    cases edge : E p q with
    | false => rfl
    | true => exact False.elim (unreachable (reachable_step E cut a ha reachable outside edge))
  · exact Nat.le_trans (roleCount_le_list _ .C (cutC cut f)
      (fun p hp => (cutLabel_C E cut f a p).mp hp)) (cutC_bound cut f)
  · exact Nat.le_trans (roleCount_le_list _ .D (cutD cut f)
      (fun p hp => (cutLabel_D E cut f a p).mp hp)) (cutD_bound cut budget)

theorem cut_obstruction (E : Adjacency n) (P : Protocol n S M) (symmetric : Symmetric E)
    (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f)
    (a b : Fin n) (ha : cut a = false) (hb : cut b = false)
    (apart : ¬ Reachable E cut a b) : ¬ SolvesOn E P f :=
  partition_obstruction E P symmetric (cutLabel E cut f a)
    (cut_partition E cut budget a b ha hb apart)

/-- The finite undirected vertex-cut convention: a population of at least
k+2, and walks between every ordered pair surviving every cut of size ≤ k.
The size condition ensures that an allowed cut leaves at least two vertices. -/
def RobustConnectivity (E : Adjacency n) (k : Nat) : Prop :=
  k + 2 ≤ n ∧ ∀ cut : Fin n → Bool, cutSize cut ≤ k →
    ∀ a b, cut a = false → cut b = false → Reachable E cut a b

theorem population_necessity_on (E : Adjacency n) (P : Protocol n S M)
    (hn : 2 ≤ n) (solves : SolvesOn E P f) : 3 * f < n :=
  ByzantinePopulation.population_necessity (masked E P) hn solves

theorem connectivity_necessity (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (hn : 2 ≤ n) (solves : SolvesOn E P f) :
    RobustConnectivity E (2 * f) := by
  have population := population_necessity_on E P hn solves
  constructor
  · by_cases zero : f = 0 <;> omega
  · intro cut budget a b ha hb
    classical
    by_cases reachable : Reachable E cut a b
    · exact reachable
    · exact False.elim (cut_obstruction E P symmetric cut budget a b ha hb reachable solves)

/-- Necessary conditions only. The n≥2 gate is essential: the one-identity
protocol deciding its own input is treated explicitly below. -/
theorem necessary_conditions (E : Adjacency n) (P : Protocol n S M)
    (symmetric : Symmetric E) (hn : 2 ≤ n) (solves : SolvesOn E P f) :
    3 * f < n ∧ RobustConnectivity E (2 * f) :=
  ⟨population_necessity_on E P hn solves, connectivity_necessity E P symmetric hn solves⟩

/-- The one-process exception solves for any fault budget; if its only
identity is faulty, correctness has no honest observers to constrain. -/
def singletonProtocol : Protocol 1 Bool Unit where
  init _ bit := bit
  send _ _ _ _ := none
  next _ _ s _ := s
  decide _ _ s := some s

theorem singleton_solvesOn (E : Adjacency 1) (f : Nat) : SolvesOn E singletonProtocol f := by
  intro r _
  have states (t : Nat) (p : Fin 1) : state (masked E singletonProtocol) r t p = r.input p := by
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  have observed (t : Nat) (p : Fin 1) :
      observe (masked E singletonProtocol) r t p = some (r.input p) := by
    change some (state (masked E singletonProtocol) r t p) = _
    rw [states]
  constructor
  · intro p _
    exact ⟨0, r.input p, observed 0 p⟩
  · intro value unanimous p hp t decision hd
    rw [observed] at hd
    exact (Option.some.inj hd).symm.trans (unanimous p hp)
  · intro p q _ _ t₀ t₁ v₀ v₁ h₀ h₁
    have eq : p = q := by apply Fin.ext; omega
    subst q
    rw [observed] at h₀ h₁
    exact (Option.some.inj h₀).symm.trans (Option.some.inj h₁)

theorem singleton_not_robust (E : Adjacency 1) (k : Nat) : ¬ RobustConnectivity E k := by
  intro h
  have := h.1
  omega

end DistributedAlgorithms.ByzantineConnectivity
