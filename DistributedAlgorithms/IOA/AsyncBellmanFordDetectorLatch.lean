import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorReport

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem root_keeps_no_parent {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root w root s a t) (noParent : s.engagesVia = none) :
    t.engagesVia = none := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := move
    rwa [post]
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,post⟩ := move
    rwa [post]
  | internal j x =>
    cases x
    exact (move.2.1 rfl).elim
  | send d frame =>
    cases frame with
    | work m =>
      obtain ⟨_,_,_,tail,_,post⟩ := move
      rwa [post]
    | acknowledgment =>
      obtain ⟨_,_,_,post⟩ := move
      simpa only [post,ackSent] using noParent
  | receive d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,post⟩ := move
      simpa only [post,ackReceived] using noParent
    | work m =>
      obtain ⟨_,post⟩ := move
      rw [post,workReceived]
      by_cases stop : s.work.stopped = true <;> simp [stop,noParent]

/-- The initiator never acquires an acknowledgment parent. -/
theorem root_has_no_parent (run : r.IsExecution (network G root w)) (n : Nat) :
    (localAt (r.stateAt n) root).engagesVia = none := by
  induction n with
  | zero =>
    have eq : localAt (r.stateAt 0) root = start G root root := run.1 (.inl root)
    rw [eq]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = root
      · have componentStep := actor_step move
        rw [here] at componentStep
        exact root_keeps_no_parent componentStep ih
      · rwa [other_endpoint move here]

private theorem local_reported_iff {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root w i s a t) :
    t.reported = true ↔ s.reported = true ∨ a = .respond i () := by
  cases a with
  | invoke _ x => exact x.elim
  | respond j x =>
    cases x
    obtain ⟨here,_,_,_,_,post⟩ := move
    simp [post,here]
  | stop j =>
    obtain ⟨_,post⟩ := move
    simp [post]
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,e,_,post⟩ := move
    simp [post,returnToParent]
  | send e frame =>
    cases frame with
    | work m =>
      obtain ⟨_,_,_,tail,_,post⟩ := move
      simp [post]
    | acknowledgment =>
      obtain ⟨_,_,_,post⟩ := move
      simp [post,ackSent]
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,post⟩ := move
      simp [post,ackReceived]
    | work m =>
      obtain ⟨_,post⟩ := move
      rw [post,workReceived]
      split
      · simp
      · split <;> simp

private theorem reported_iff_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) :
    (localAt t root).reported = true ↔ (localAt s root).reported = true ∨ a = .respond root () := by
  by_cases here : actor G a = root
  · have step := actor_step move
    rw [here] at step
    exact local_reported_iff step
  · have notReport : a ≠ .respond root () := by rintro rfl; exact here rfl
    simp [other_endpoint move here,notReport]

/-- The root latch witnesses an earlier actual completion report. -/
theorem reported_iff_occurred (run : r.IsExecution (network G root w)) (n : Nat) :
    (localAt (r.stateAt n) root).reported = true ↔
      ∃ (j : Nat) (_ : j < n) (t : Config Node Edge), r.events.get? j = some (.respond root (),t) := by
  induction n with
  | zero =>
    have init : localAt (r.stateAt 0) root = start G root root := run.1 (.inl root)
    simp [init,start]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none =>
      have same : r.stateAt (n+1) = r.stateAt n := by simp [Path.stateAt,hit]
      rw [same,ih]
      constructor
      · rintro ⟨j,earlier,t,occurs⟩
        exact ⟨j,earlier.trans (Nat.lt_succ_self _),t,occurs⟩
      · rintro ⟨j,earlier,t,occurs⟩
        have before : j < n := by
          by_contra! atOrAfter
          rw [show j = n by omega,hit] at occurs
          contradiction
        exact ⟨j,before,t,occurs⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit,reported_iff_step (run.2 _ _ _ hit),ih]
      constructor
      · rintro (⟨j,earlier,u,occurs⟩ | rfl)
        · exact ⟨j,earlier.trans (Nat.lt_succ_self _),u,occurs⟩
        · exact ⟨n,Nat.lt_succ_self _,t,hit⟩
      · rintro ⟨j,earlier,u,occurs⟩
        by_cases same : j = n
        · subst j
          have pair := Option.some.inj (hit.symm.trans occurs)
          exact Or.inr (congrArg Prod.fst pair)
        · exact Or.inl ⟨j,by omega,u,occurs⟩

/-- Two actual completion reports from the root occur at the same event. -/
theorem report_unique (run : r.IsExecution (network G root w))
    {j k : Nat} {s t : Config Node Edge}
    (first : r.events.get? j = some (.respond root (),s))
    (second : r.events.get? k = some (.respond root (),t)) : j = k := by
  have impossible {a b : Nat} {x y : Config Node Edge}
      (earlier : a < b) (low : r.events.get? a = some (.respond root (),x))
      (high : r.events.get? b = some (.respond root (),y)) : False := by
    have reported := (reported_iff_occurred run b).mpr ⟨a,earlier,x,low⟩
    have componentStep := actor_step (run.2 _ _ _ high)
    obtain ⟨_,_,_,_,fresh,_⟩ := componentStep
    change (localAt (r.stateAt b) root).reported = false at fresh
    rw [reported] at fresh
    contradiction
  rcases Nat.lt_trichotomy j k with earlier | equal | later
  · exact (impossible earlier first second).elim
  · exact equal
  · exact (impossible later second first).elim

end DistributedAlgorithms.AsyncBellmanFord.Detector
