import DistributedAlgorithms.WeakPopulation

/-!
# Weak agreement on a symmetric communication graph (§6.6)

In the companion's graph lift of the weak-agreement argument, sheet `i`
contains one copy of each nominal identity. The only inter-sheet links join
D in sheet `i` to A in sheet `i+1`. Each finite observation unfolds finitely
many rounds of the protocol. Correctness is used only in ordinary executions.
-/

namespace DistributedAlgorithms.WeakGraph

open ByzantineLower (Protocol Run state observe faultCount)
open ByzantineConnectivity (Adjacency Symmetric masked networkInbox masked_state_succ
  Role roleCount Partition cutSize cutLabel cut_partition Reachable RobustConnectivity)
open WeakByzantine (WeakCorrect WeakSolves)

universe u v
variable {n f : Nat} {S : Type u} {M : Type v}

/-- Sheet of sender `p` as seen by receiver `q` in sheet `i`. -/
def sourceSheet (label : Fin n → Role) (i : Int) (q p : Fin n) : Int :=
  match label q, label p with
  | .A, .D => i - 1
  | .D, .A => i + 1
  | _, _ => i

@[simp] theorem sourceSheet_self (label : Fin n → Role) (i : Int) (p : Fin n) :
    sourceSheet label i p p = i := by
  unfold sourceSheet
  cases label p <;> rfl

theorem sourceSheet_bounds (label : Fin n → Role) (i : Int) (q p : Fin n) :
    i - 1 ≤ sourceSheet label i q p ∧ sourceSheet label i q p ≤ i + 1 := by
  unfold sourceSheet
  split <;> omega

section Cover
variable (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role)

/-- Receiver then sender. The masked send retains the nominal self port even
when the graph omits its diagonal. -/
def coverInbox (t : Nat) (old : Int → Fin n → S) (i : Int) (q p : Fin n) : Option M :=
  (masked E P).send p q t (old (sourceSheet label i q p) p)

/-- At boundary zero every identity in a sheet receives its sheet's input.
At a successor boundary it applies the nominal update to its selected ports. -/
def coverState (input : Int → Bool) : Nat → Int → Fin n → S
  | 0, i, p => P.init p (input i)
  | t + 1, i, p => P.next p t (coverState input t i p)
      (coverInbox E P label t (coverState input t) i p)

/-- The nominal decision method inspects the local state at this boundary. -/
def coverObserve (input : Int → Bool) (t : Nat) (i : Int) (p : Fin n) : Option Bool :=
  P.decide p t (coverState E P label input t i p)

/-- Agreement of the inputs on the closed radius-`t` interval implies equality
of the complete state at its center after `t` rounds. -/
theorem cover_locality (a b : Int → Bool) (t : Nat) (i : Int) (p : Fin n)
    (eqOn : ∀ j, i - t ≤ j → j ≤ i + t → a j = b j) :
    coverState E P label a t i p = coverState E P label b t i p := by
  induction t generalizing i p with
  | zero => simp [coverState, eqOn i (by omega) (by omega)]
  | succ t ih =>
    have near (j : Int) (q : Fin n) (lo : i - 1 ≤ j) (hi : j ≤ i + 1) :=
      ih j q (fun k hk hk' => eqOn k (by omega) (by omega))
    rw [coverState, coverState, near i p (by omega) (by omega)]
    congr 1
    funext q
    unfold coverInbox
    rw [near _ q (sourceSheet_bounds label i p q).1 (sourceSheet_bounds label i p q).2]

/-- All identities are good and receive the same input. -/
def uniformRun (bit : Bool) : Run n M where
  input _ := bit
  good _ := true
  faultyWire _ _ _ := none

theorem uniform_faultCount (bit : Bool) : faultCount (uniformRun (n := n) (M := M) bit) = 0 := by
  simp [faultCount, uniformRun]

theorem constant_state (bit : Bool) (t : Nat) (i : Int) (p : Fin n) :
    coverState E P label (fun _ => bit) t i p = state (masked E P) (uniformRun bit) t p := by
  induction t generalizing i p with
  | zero => rfl
  | succ t ih =>
    rw [coverState, masked_state_succ, ih]
    congr 1
    funext q
    by_cases self : q = p
    · subst q
      simp [coverInbox, masked, ih]
    · simp [coverInbox, masked, networkInbox, uniformRun, self, ih]

theorem uniform_state_of_ball (input : Int → Bool) (t : Nat) (i : Int) (p : Fin n) (bit : Bool)
    (ball : ∀ j, i - t ≤ j → j ≤ i + t → input j = bit) :
    coverState E P label input t i p = state (masked E P) (uniformRun bit) t p :=
  (cover_locality E P label input (fun _ => bit) t i p ball).trans (constant_state E P label bit t i p)

end Cover

inductive Projection where
  | straight | seam
  deriving DecidableEq, Repr

def Projection.badRole : Projection → Role
  | .straight => .D
  | .seam => .C

def projectedSheet (label : Fin n → Role) (view : Projection) (i : Int) (p : Fin n) : Int :=
  match view with
  | .straight => i
  | .seam => if label p = .A then i + 1 else i

section Projections
variable (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role) (input : Int → Bool)

/-- Each transcript entry uses the receiver's selected sender, even on a
nonedge. The ordinary receive mask applies when the protocol consumes it. -/
def projectedRun (view : Projection) (i : Int) : Run n M where
  input p := input (projectedSheet label view i p)
  good p := decide (label p ≠ view.badRole)
  faultyWire t p q := P.send p q t
    (coverState E P label input t (sourceSheet label (projectedSheet label view i q) q p) p)

theorem projected_faultCount (view : Projection) (i : Int) :
    faultCount (projectedRun E P label input view i) = roleCount label view.badRole := by
  simp [faultCount, projectedRun, roleCount]

theorem projected_budget (part : Partition E label f) (view : Projection) (i : Int) :
    faultCount (projectedRun E P label input view i) ≤ f := by
  rw [projected_faultCount]
  cases view with
  | straight => exact part.D_bound
  | seam => exact part.C_bound

/-- Honest neighbors joined by an edge use exactly their represented sheets.
Symmetry rules out the reverse B–A edge in the seam view. -/
theorem projected_sources (sym : Symmetric E)
    (noAB : ∀ a b, label a = .A → label b = .B → E a b = false)
    (view : Projection) (i : Int) (q p : Fin n)
    (hq : label q ≠ view.badRole) (hp : label p ≠ view.badRole) (edge : E p q = true) :
    sourceSheet label (projectedSheet label view i q) q p = projectedSheet label view i p := by
  have noBA (a b : Fin n) (ha : label a = .A) (hb : label b = .B) : E b a = false :=
    (sym b a).trans (noAB a b ha hb)
  cases view <;> cases lq : label q <;> cases lp : label p <;>
    simp_all [Projection.badRole, projectedSheet, sourceSheet]

/-- Equality of the complete local states of all represented good identities
at each boundary of the actual masked run. -/
theorem projected_state (sym : Symmetric E) (part : Partition E label f)
    (view : Projection) (i : Int) (t : Nat) (q : Fin n) (hq : label q ≠ view.badRole) :
    state (masked E P) (projectedRun E P label input view i) t q =
      coverState E P label input t (projectedSheet label view i q) q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    rw [masked_state_succ, coverState, ih q hq]
    congr 1
    funext p
    by_cases self : p = q
    · subst p
      simpa [coverInbox, masked] using congrArg (P.send q q t) (ih q hq)
    · cases edge : E p q with
      | false => simp [networkInbox, coverInbox, masked, self, edge]
      | true =>
        by_cases hp : label p = view.badRole
        · simp [networkInbox, coverInbox, masked, projectedRun, self, edge, hp]
        · have src := projected_sources E label sym part.no_AB view i q p hq hp edge
          simpa [networkInbox, coverInbox, masked, projectedRun, self, edge, hp, src] using
            congrArg (P.send p q t) (ih p hp)

theorem projected_observe (sym : Symmetric E) (part : Partition E label f)
    (view : Projection) (i : Int) (t : Nat) (q : Fin n) (hq : label q ≠ view.badRole) :
    observe (masked E P) (projectedRun E P label input view i) t q =
      coverObserve E P label input t (projectedSheet label view i q) q :=
  congrArg (P.decide q t) (projected_state E P label input sym part view i t q hq)

end Projections

/-- Termination supplies this observer's time. Both validity premises hold in
this particular execution, including the inputs of every identity. -/
theorem uniform_decision (P : Protocol n S M) (solves : WeakSolves P f) (p : Fin n) (v : Bool) :
    ∃ t, observe P (uniformRun v) t p = some v := by
  have correct := solves (uniformRun v) (by rw [uniform_faultCount]; exact Nat.zero_le _)
  obtain ⟨t, w, seen⟩ := correct.termination p rfl
  have eq := correct.validity v (fun _ => rfl) (fun _ => rfl) p rfl t w seen
  exact ⟨t, eq ▸ seen⟩

section Events
variable (E : Adjacency n) (P : Protocol n S M) (label : Fin n → Role) (input : Int → Bool)
    (sym : Symmetric E) (part : Partition E label f)
include sym part

/-- Compare two represented events in one execution, at their own times. -/
theorem projected_agreement (view : Projection) (i : Int)
    (correct : WeakCorrect (masked E P) (projectedRun E P label input view i))
    {p q : Fin n} (hp : label p ≠ view.badRole) (hq : label q ≠ view.badRole)
    {t u : Nat} {v w : Bool}
    (first : coverObserve E P label input t (projectedSheet label view i p) p = some v)
    (second : coverObserve E P label input u (projectedSheet label view i q) q = some w) : v = w :=
  correct.agreement p q (decide_eq_true hp) (decide_eq_true hq) t u v w
    ((projected_observe E P label input sym part view i t p hp).trans first)
    ((projected_observe E P label input sym part view i u q hq).trans second)

private theorem transfer_event (solves : WeakSolves (masked E P) f) (view : Projection) (i : Int)
    {p q : Fin n} (hp : label p ≠ view.badRole) (hq : label q ≠ view.badRole) {v : Bool}
    (start : ∃ t, coverObserve E P label input t (projectedSheet label view i p) p = some v) :
    ∃ u, coverObserve E P label input u (projectedSheet label view i q) q = some v := by
  have correct := solves _ (projected_budget E P label input part view i)
  obtain ⟨t, first⟩ := start
  obtain ⟨u, w, second⟩ := correct.termination q (decide_eq_true hq)
  rw [projected_observe E P label input sym part view i u q hq] at second
  have eq := projected_agreement E P label input sym part view i correct hp hq first second
  exact ⟨u, eq ▸ second⟩

/-- In each step, the straight run carries Aᵢ's event to Bᵢ. The seam run
reproduces that very Bᵢ event and supplies the next Aᵢ₊₁ event. -/
theorem propagate_event (solves : WeakSolves (masked E P) f)
    (a b : Fin n) (ha : label a = .A) (hb : label b = .B) (i : Int) {v : Bool}
    (start : ∃ t, coverObserve E P label input t i a = some v) (d : Nat) :
    ∃ t, coverObserve E P label input t (i + d) a = some v := by
  induction d with
  | zero => simpa using start
  | succ d ih =>
    let j := i + (d : Int)
    have atB := transfer_event E P label input sym part solves .straight j (p := a) (q := b)
      (by simp [Projection.badRole, ha]) (by simp [Projection.badRole, hb]) ih
    have atA := transfer_event E P label input sym part solves .seam j (p := b) (q := a)
      (by simp [Projection.badRole, hb]) (by simp [Projection.badRole, ha])
      (by simpa [projectedSheet, hb] using atB)
    simpa [projectedSheet, ha, j, Int.add_assoc] using atA

end Events

def stepInput (i : Int) : Bool := decide (0 ≤ i)

/-- Two failure-free decision times determine the centers in the stepped
input. Eventual termination and agreement in the projected runs then carry
the left value all the way to the right observer. -/
theorem weak_partition_obstruction (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (label : Fin n → Role) (part : Partition E label f) : ¬ WeakSolves (masked E P) f := by
  intro solves
  obtain ⟨a, ha⟩ := part.A_nonempty
  obtain ⟨b, hb⟩ := part.B_nonempty
  obtain ⟨t₀, h₀⟩ := uniform_decision (masked E P) solves a false
  obtain ⟨t₁, h₁⟩ := uniform_decision (masked E P) solves a true
  let left : Int := -(t₀ : Int) - 1
  let right : Int := t₁
  have center (i : Int) (t : Nat) (v : Bool) (ball : ∀ j, i - t ≤ j → j ≤ i + t → stepInput j = v)
      (seen : observe (masked E P) (uniformRun v) t a = some v) :
      coverObserve E P label stepInput t i a = some v := by
    unfold coverObserve
    rw [uniform_state_of_ball E P label stepInput t i a v ball]
    exact seen
  have atLeft := center left t₀ false (by
    intro j _ hi
    exact decide_eq_false (by dsimp [left] at hi; omega)) h₀
  have atRight := center right t₁ true (by
    intro j lo _
    exact decide_eq_true (by dsimp [right] at lo; omega)) h₁
  obtain ⟨u, carried⟩ := propagate_event E P label stepInput sym part solves a b ha hb left
    ⟨t₀, atLeft⟩ (t₀ + 1 + t₁)
  rw [show left + ((t₀ + 1 + t₁ : Nat) : Int) = right by dsimp [left, right]; omega] at carried
  have correct := solves _ (projected_budget E P label stepInput part .straight right)
  have good : label a ≠ Projection.straight.badRole := by simp [Projection.badRole, ha]
  exact Bool.false_ne_true
    (projected_agreement E P label stepInput sym part .straight right correct good good carried atRight)

theorem weak_cut_obstruction (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (cut : Fin n → Bool) (budget : cutSize cut ≤ 2 * f)
    (a b : Fin n) (ha : cut a = false) (hb : cut b = false) (apart : ¬ Reachable E cut a b) :
    ¬ WeakSolves (masked E P) f :=
  weak_partition_obstruction E P sym (cutLabel E cut f a) (cut_partition E cut budget a b ha hb apart)

/-- The weak population lower bound applies to the masked protocol itself.
A cut disconnecting any two survivors contradicts weak agreement separately. -/
theorem weak_connectivity_necessity (E : Adjacency n) (P : Protocol n S M) (sym : Symmetric E)
    (hn : 3 ≤ n) (solves : WeakSolves (masked E P) f) :
    3 * f < n ∧ RobustConnectivity E (2 * f) := by
  have size := WeakPopulation.weak_population_necessity (masked E P) hn solves
  refine ⟨size, ?_, ?_⟩
  · by_cases zero : f = 0 <;> omega
  · intro cut budget a b ha hb
    by_contra apart
    exact weak_cut_obstruction E P sym cut budget a b ha hb apart solves

/-- Graph solvability for Type 0 witnesses. The population gate admits the
weak size lower bound. Graph EIG supplies the positive direction. -/
theorem weak_graph_iff (E : Adjacency n) (sym : Symmetric E) (hn : 3 ≤ n) :
    (∃ (S M : Type) (P : Protocol n S M), WeakSolves (masked E P) f) ↔
      3 * f < n ∧ RobustConnectivity E (2 * f) := by
  constructor
  · rintro ⟨S, M, P, solves⟩
    exact weak_connectivity_necessity E P sym hn solves
  · rintro ⟨size, robust⟩
    exact ⟨_, _, _, WeakByzantine.graphEIG_weak_solves false E sym (by omega) size robust⟩

end DistributedAlgorithms.WeakGraph
