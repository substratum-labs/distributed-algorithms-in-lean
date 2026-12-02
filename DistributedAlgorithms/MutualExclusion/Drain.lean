import DistributedAlgorithms.MutualExclusion.ReturningUsers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite descent for the returning environment. A suffix boundary also exists
when the path is finite, since its terminal state repeats on the boundary clock. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

variable {n : Nat} {M : Signature n} {A : Machine M}

def isPort {i} : Op (ports M) i → Bool
  | .port .. => true
  | _ => false

def weight : Region → Nat
  | .trying => 3
  | .critical => 2
  | .exit => 1
  | .remainder => 0

def remaining (s : Config (returning M)) := ∑ i, weight (regionAt (returning M) s i)

/-- Every real port occurrence consumes one of the finitely many outstanding
phase transitions. A private user action is impossible once its flag is down. -/
theorem remaining_step_of_wellFormed
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source) {s t : Config (returning M)} {a : Label M}
    (reach : Reachable A _ s) (quiet : Retired s) (st : (closed A _).step s a t) :
    remaining t ≤ remaining s ∧ (isPort a.2 = true → remaining t < remaining s) := by
  obtain ⟨i,op⟩ := a
  let cost (u : Config (returning M)) j := weight (regionAt (returning M) u j)
  have away j (ne : j ≠ i) : cost t j = cost s j :=
    congrArg (fun u => weight u.1) (st.2.2 j ne)
  have own : cost t i ≤ cost s i ∧ (isPort op = true → cost t i < cost s i) := by
    have h := st.2.1
    cases op with
    | port d b => cases d with
      | input =>
        change Request at b
        cases b with
        | tryEntry => exact False.elim (Bool.noConfusion ((quiet i).symm.trans (h.2.2.1 rfl)))
        | release =>
          change weight (t.2 i).1 ≤ weight (s.2 i).1 ∧ (_ → weight (t.2 i).1 < weight (s.2 i).1)
          rw [h.1,h.2.1]
          exact ⟨by decide, fun _ => by decide⟩
      | output =>
        have src := wf _ reach i b t st
        have dst := (returning M).receives h
        change weight (regionAt _ t i) ≤ weight (regionAt _ s i) ∧
          (_ → weight (regionAt _ t i) < weight (regionAt _ s i))
        change regionAt _ t i = Reply.target b at dst
        rw [src,dst]
        change Reply at b
        cases b <;> exact ⟨by decide,fun _ => by decide⟩
    | user a => exact False.elim (Bool.noConfusion ((quiet i).symm.trans h.1))
    | _ => exact ⟨(congrArg (fun u => weight u.1) h).le,fun he => by cases he⟩
  have all j (_ : j ∈ Finset.univ) : cost t j ≤ cost s j := by
    by_cases eq : j = i
    · exact eq ▸ own.1
    · exact (away j eq).le
  exact ⟨Finset.sum_le_sum all,fun port => Finset.sum_lt_sum all ⟨i,Finset.mem_univ i,own.2 port⟩⟩

private theorem release_enabled {s : Config (returning M)} {i} (holder : (s.2 i).1 = .critical) :
    (tasks A (returning M)).Enabled (i,false) s := by
  obtain ⟨q,hq⟩ := A.procInput (i := i) Request.release (s.1.proc i)
  refine ⟨⟨i,.port .input .release⟩, (⟨Function.update s.1.proc i q,s.1.heap⟩,
    Function.update s.2 i (.exit,false)),rfl,
    ⟨⟨?_,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,?_,fun _ ne => Function.update_of_ne ne ..⟩
  · simpa using hq
  · refine ⟨holder, ?_, fun eq => Request.noConfusion eq, fun _ => ?_⟩ <;>
      simp [Request.target]

/-- A holder in the replacement run actually emits its release. Weak fairness
is applied to the whole user task, whose only possible event here is release. -/
theorem holder_returns_of_wellFormed
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k i}
    (quiet : Retired (r.stateAt k)) (holder : At r k i = .critical) :
    ∃ l ≥ k, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t) := by
  by_contra! never
  have holds {l} (le : k ≤ l) : At r l i = .critical := by
    induction le with
    | refl => exact holder
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa only [At,Path.stateAt,he] using ih
      | some e =>
        obtain ⟨⟨j,op⟩,t⟩ := e
        have st := fair.1.2 l _ t he
        change regionAt _ (r.stateAt (l+1)) i = _
        rw [Path.stateAt,he]
        by_cases eq : i = j
        · subst j
          have usr := st.2.1
          cases op with
          | port d b => cases d with
            | input =>
              change Request at b
              cases b with
              | release => exact False.elim (never l le t he)
              | tryEntry => exact False.elim (Region.noConfusion (ih.symm.trans usr.1))
            | output =>
              have src := wf _ (reachable_at fair.1 l) i b t st
              change Reply at b
              cases b <;> exact False.elim (Region.noConfusion (ih.symm.trans src))
          | user b => exact usr.2.trans ih
          | _ => exact (congrArg Prod.fst usr).trans ih
        · exact (congrArg Prod.fst (st.2.2 i eq)).trans ih
  rcases fair.2 (i,false) with acts | off
  · obtain ⟨l,le,⟨j,op⟩,t,he,mem⟩ := acts k
    obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
    have usr := (fair.1.2 l _ t he).2.1
    cases op with
    | port d b => cases d with
      | input =>
        change Request at b
        cases b with
        | release => exact never l le t he
        | tryEntry => exact Region.noConfusion ((holds le).symm.trans usr.1)
      | output => cases kind
    | user b => exact Bool.noConfusion ((retired_suffix fair.1.2 quiet le j).symm.trans usr.1)
    | _ => cases kind
  · obtain ⟨l,le,disabled⟩ := off k
    exact disabled (release_enabled (holds le))

/-- Choose a boundary of least remaining weight. Any outstanding region there
would force a later port, contradicting minimality after that occurrence. -/
theorem finite_drain_of_progress
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source)
    {r : Path (Config (returning M)) (Label M)}
    (entry : ∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant)
    (exiting : ∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done)
    (fair : r.IsFairExecution (tasks A (returning M))) {k} (quiet : Retired (r.stateAt k)) :
    ∃ l ≥ k, ∀ i, At r l i = .remainder := by
  classical
  let w (l : Nat) := remaining (r.stateAt l)
  have attained : ∃ m, ∃ l ≥ k, w l = m := ⟨w k,k,le_rfl,rfl⟩
  obtain ⟨l,kl,minimal⟩ := Nat.find_spec attained
  have step {j} (kj : k ≤ j) : w (j+1) ≤ w j := by
    cases he : r.events.get? j with
    | none => simp [w,Path.stateAt,he]
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa only [w,Path.stateAt,he] using (remaining_step_of_wellFormed wf (reachable_at fair.1 j)
        (retired_suffix fair.1.2 quiet kj) (fair.1.2 j a t he)).1
  have upper {j} (lj : l ≤ j) : w j ≤ w l := by
    induction lj with
    | refl => exact le_rfl
    | step le ih => exact (step (kl.trans le)).trans ih
  have noPort {j a t} (lj : l ≤ j) (he : r.events.get? j = some (a,t))
      (port : isPort a.2 = true) : False := by
    have ub := upper lj
    have drop := (remaining_step_of_wellFormed wf (reachable_at fair.1 j) (retired_suffix fair.1.2 quiet
      (kl.trans lj)) (fair.1.2 j a t he)).2 port
    have lt : w (j+1) < w j := by simpa only [w,Path.stateAt,he] using drop
    have lb := Nat.find_min' attained (show ∃ m ≥ k, w m = w (j+1) from
      ⟨j+1,by omega,rfl⟩)
    omega
  have noHolder i : At r l i ≠ .critical := by
    intro h
    obtain ⟨j,lj,t,he⟩ := holder_returns_of_wellFormed wf fair (retired_suffix fair.1.2 quiet kl) h
    exact noPort lj he rfl
  refine ⟨l,kl,fun i => ?_⟩
  cases h : At r l i with
  | remainder => rfl
  | critical => exact (noHolder i h).elim
  | trying =>
    obtain ⟨j,lj,_,_,he⟩ := entry l ⟨i,h⟩ noHolder
    exact (noPort lj he rfl).elim
  | exit =>
    obtain ⟨j,lj,_,_,he⟩ := exiting l ⟨i,h⟩
    exact (noPort lj he rfl).elim

theorem remaining_step (sol : Solves A) {s t : Config (returning M)} {a : Label M}
    (reach : Reachable A _ s) (quiet : Retired s) (st : (closed A _).step s a t) :
    remaining t ≤ remaining s ∧ (isPort a.2 = true → remaining t < remaining s) :=
  remaining_step_of_wellFormed (sol.wellFormed _) reach quiet st

theorem holder_returns (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k i}
    (quiet : Retired (r.stateAt k)) (holder : At r k i = .critical) :
    ∃ l ≥ k, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t) :=
  holder_returns_of_wellFormed (sol.wellFormed _) fair quiet holder

theorem finite_drain (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k} (quiet : Retired (r.stateAt k)) :
    ∃ l ≥ k, ∀ i, At r l i = .remainder :=
  finite_drain_of_progress (sol.wellFormed _)
    (sol.entryProgress _ _ (tasks_process ..) r fair)
    (sol.exitProgress _ _ (tasks_process ..) r fair) fair quiet

/-- In a finite fair path the minimum-weight argument reaches the actual
terminal state, even if its witness uses a later padded boundary. -/
theorem terminal_remainder (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {xs}
    (finite : r.events = Word.ofList xs) (quiet : Retired (r.stateAt xs.length)) :
    ∀ i, At r xs.length i = .remainder := by
  obtain ⟨l,le,all⟩ := finite_drain sol fair quiet
  have ends : r.events.get? xs.length = none := by simp [finite,Word.ofList]
  have same {j} (hj : xs.length ≤ j) : r.stateAt j = r.stateAt xs.length := by
    induction hj with
    | refl => rfl
    | step le ih => simpa only [Path.stateAt,r.events.none_of_le ends le] using ih
  simpa only [At,same le] using all

end DistributedAlgorithms.MutualExclusion
