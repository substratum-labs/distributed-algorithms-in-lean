import DistributedAlgorithms.MutualExclusion.Enabledness
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-! Lynch, *Distributed Algorithms* (1996), §10.4, Theorem 10.8, pp. 277–278. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}

abbrev ReplyAt (r : Path (Config U) (Label M)) (l : Nat) (i : Fin n) (b : Reply) :=
  ∃ t, r.events.get? l = some (⟨i,.port .output b⟩,t)

/-- The process takes one of its controlled steps from a trying state. -/
def TryingStep (r : Path (Config U) (Label M)) (s : Nat) (i : Fin n) :=
  At r s i = .trying ∧ ∃ a t, r.events.get? s = some (a,t) ∧ Owned i a

/-- Positions of j's grants strictly after s, within i's same trying episode. -/
def bypasses (r : Path (Config U) (Label M)) (s : Nat) (i j : Fin n) : Set Nat :=
  {l | s < l ∧ (∀ m, s < m → m ≤ l → At r m i = .trying) ∧ ReplyAt r l j .grant}

/-- Each peer has its own budget. Extended cardinality also counts an infinite
set of grant positions, so a finite bound rules that case out. -/
def BoundedBypass (A : Machine M) (U : Collection M) (k : Nat) : Prop :=
  ∀ r, r.IsExecution (closed A U) → ∀ s i, TryingStep r s i →
    ∀ j, j ≠ i → (bypasses r s i j).encard ≤ k

def HoldersReturn (r : Path (Config U) (Label M)) : Prop :=
  ∀ s i, At r s i = .critical →
    ∃ l ≥ s, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t)

/-- The witnessed output serves this particular user at its pending boundary. -/
def IndividualService (r : Path (Config U) (Label M)) (b : Reply) : Prop :=
  ∀ s i, At r s i = b.source → ∃ l ≥ s, ReplyAt r l i b

variable {P : TaskPartition (closed A U)} {r : Path (Config U) (Label M)}

def LockoutFree (P : TaskPartition (closed A U)) : Prop :=
  ∀ r, r.IsFairExecution P →
    (HoldersReturn r → IndividualService r .grant) ∧ IndividualService r .done

private theorem trying_persists (sol : Solves A) (run : r.IsExecution (closed A U))
    {s i} (waiting : At r s i = .trying) (never : ∀ l ≥ s, ¬ ReplyAt r l i .grant)
    {l} (le : s ≤ l) : At r l i = .trying := by
  induction le with
  | refl => exact waiting
  | @step m hm ih =>
    cases he : r.events.get? m with
    | none => simpa only [At,Path.stateAt,he] using ih
    | some e =>
      obtain ⟨⟨j,op⟩,t⟩ := e
      have st := run.2 m _ t he
      change regionAt U (r.stateAt (m+1)) i = _
      rw [Path.stateAt,he]
      by_cases eq : i = j
      · subst j
        cases op with
        | port d b => cases d with
          | input =>
            have src := (U.sends st.2.1).1
            change Request at b
            cases b <;> cases ih.symm.trans src
          | output =>
            change Reply at b
            cases b with
            | grant => exact (never m hm ⟨t,he⟩).elim
            | done => cases ih.symm.trans (sol.wellFormed U _ (reachable_at run m) i _ t st)
        | user b => exact (U.silent st.2.1).trans ih
        | _ => exact (congrArg U.region st.2.1).trans ih
      · exact (congrArg U.region (st.2.2 i eq)).trans ih

/-- Lemma 10.1 continuously enables i's process task. Weak fairness supplies
a real step. Choose the earliest one at or after the waiting boundary. -/
theorem eventually_trying_step (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (stays : ∀ l ≥ s, At r l i = .trying) :
    ∃ l ≥ s, TryingStep r l i ∧ ∀ m, s ≤ m → m < l → ¬ TryingStep r m i := by
  classical
  have occurs : ∃ l, s ≤ l ∧ TryingStep r l i := by
    obtain ⟨c,mem⟩ := classes.process i
    rcases fair.2 c with acts | off
    · obtain ⟨l,le,a,t,he,member⟩ := acts s
      exact ⟨l,le,stays l le,a,t,he,(mem a).1 member⟩
    · obtain ⟨l,le,disabled⟩ := off s
      obtain ⟨a,t,own,st⟩ := enabled_of_active sol (reachable_at fair.1 l) (Or.inl (stays l le))
      exact (disabled ⟨a,t,(mem a).2 own,st⟩).elim
  obtain ⟨le,step⟩ := Nat.find_spec occurs
  exact ⟨_,le,step,fun _ hm lt earlier => Nat.find_min occurs lt ⟨hm,earlier⟩⟩

/-- Immediately after a release the actor is in E. Every other user was
outside C by mutual exclusion and keeps its entire local state. -/
private theorem clear_after_release (sol : Solves A) (run : r.IsExecution (closed A U))
    {l i t} (he : r.events.get? l = some (⟨i,.port .input .release⟩,t)) :
    ∀ j, At r (l+1) j ≠ .critical := by
  have st := run.2 l _ t he
  obtain ⟨holds,exits⟩ := U.sends st.2.1
  intro j
  simp only [At,Path.stateAt,he]
  by_cases eq : j = i
  · subst j
    exact fun h => Region.noConfusion (exits.symm.trans h)
  · intro h
    have old := (congrArg U.region (st.2.2 j eq)).symm.trans h
    exact eq (sol.mutex U _ (reachable_at run l) j i old holds)

/-- On a persistent wait, global entry progress can be applied beyond every
boundary. If occupied, use the boundary immediately after a holder's release. -/
theorem grants_during_persistent_try (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) (returns : HoldersReturn r) {s i}
    (stays : ∀ l ≥ s, At r l i = .trying) (m : Nat) (hm : s ≤ m) :
    ∃ l ≥ m, Emits r l .grant := by
  by_cases held : ∃ j, At r m j = .critical
  · obtain ⟨j,hj⟩ := held
    obtain ⟨v,hv,t,he⟩ := returns m j hj
    have after : s ≤ v+1 := by omega
    obtain ⟨l,hl,grant⟩ := sol.entryProgress U P classes r fair (v+1)
      ⟨i,stays _ after⟩ (clear_after_release sol fair.1 he)
    exact ⟨l,by omega,grant⟩
  · exact sol.entryProgress U P classes r fair m ⟨i,stays m hm⟩ (fun j h => held ⟨j,h⟩)

/-- The peer grant sets are finite, hence their union over the finite
population has an upper bound. A later actual grant contradicts that bound. -/
theorem trying_service_of_bounded_bypass (sol : Solves A) (classes : ProcessTasks P)
    {k} (bound : BoundedBypass A U k) (fair : r.IsFairExecution P)
    (returns : HoldersReturn r) : IndividualService r .grant := by
  intro s i waiting
  by_contra denied
  have never (l) (hl : s ≤ l) (grant : ReplyAt r l i .grant) := denied ⟨l,hl,grant⟩
  have stays := fun m hm => trying_persists sol fair.1 waiting never (l := m) hm
  obtain ⟨v,hv,step,_⟩ := eventually_trying_step sol classes fair stays
  have finite (j : Fin n) : (bypasses r v i j).Finite := by
    by_cases eq : j = i
    · subst j
      apply Set.finite_empty.subset
      intro l hl
      exact (never l (hv.trans hl.1.le) hl.2.2).elim
    · exact Set.finite_of_encard_le_coe (bound r fair.1 v i step j eq)
  obtain ⟨last,upper⟩ := (Set.finite_iUnion finite).bddAbove
  obtain ⟨l,hl,j,t,he⟩ := grants_during_persistent_try sol classes fair returns stays
    (max last v + 1) (by omega)
  have hit : l ∈ bypasses r v i j := ⟨by omega, fun m hm _ => stays m (by omega), t, he⟩
  have := upper (Set.mem_iUnion.mpr ⟨j,hit⟩)
  omega

/-- Theorem 10.8 for a fixed composition. Exit service has no condition on
holders. The bound applies to all executions, including unfair prefixes. -/
theorem theorem_10_8 (sol : Solves A) (classes : ProcessTasks P) {k : Nat}
    (bound : BoundedBypass A U k)
    (exitService : ∀ r, r.IsFairExecution P → IndividualService r .done) : LockoutFree P := by
  intro r fair
  exact ⟨trying_service_of_bounded_bypass sol classes bound fair, exitService r fair⟩

end DistributedAlgorithms.MutualExclusion
