import DistributedAlgorithms.IOA.AsyncLCRModel
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.IOA.TaskDeadlines

/-! Safety follows from the route of an individual carried ID. -/
namespace DistributedAlgorithms.AsyncLCR

open IOA
open DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

/-- An ID at an outbound queue or at its link's source has passed every
intermediate process on a strict clockwise prefix of its own lap. -/
def TagPath (uid : Fin n → Nat) (value : Nat) (atNode : Fin n) : Prop :=
  ∃ origin k, k < n ∧ uid origin = value ∧ advance origin k = atNode ∧
    ∀ j, 0 < j → j ≤ k → uid (advance origin j) < value

private theorem tag_origin (uid : Fin n → Nat) (i : Fin n) : TagPath uid (uid i) i := by
  refine ⟨i, 0, Nat.pos_of_ne_zero (NeZero.ne n), rfl, advance_zero _, ?_⟩
  omega

theorem tag_advance {v : Nat} {e : Fin n} (tag : TagPath uid v e)
    (larger : uid (advance e 1) < v) : TagPath uid v (advance e 1) := by
  obtain ⟨origin, k, bound, id, pos, path⟩ := tag
  have next : advance origin (k + 1) = advance e 1 := by rw [← advance_add, pos]
  have within : k + 1 < n := by
    by_contra! long
    have lap : k + 1 = n := by omega
    rw [lap, advance_lap] at next
    rw [← next, id] at larger
    exact (Nat.lt_irrefl _ larger)
  refine ⟨origin, k+1, within, id, next, ?_⟩
  intro j positive before
  by_cases old : j ≤ k
  · exact path j positive old
  · rw [show j = k+1 by omega, next]
    exact larger

theorem returning_is_maximum (distinct : Function.Injective uid) {e : Fin n}
    (tag : TagPath uid (uid (advance e 1)) e) : LCR.IsMaximum uid (advance e 1) := by
  obtain ⟨origin, k, bound, id, pos, path⟩ := tag
  have same := distinct id
  have next : advance origin (k + 1) = origin := by rw [← advance_add, pos, ← same]
  have lap : k + 1 = n := by
    by_contra neq
    exact before_lap_ne origin (by omega) (by omega) next
  intro j
  by_cases equal : j = origin
  · rw [equal, same]
  · obtain ⟨distance, positive, proper, reached⟩ := reaches_before_lap origin j equal
    have lower := path distance positive (by omega)
    rw [reached] at lower
    exact lower.le

def NodeSafe (uid : Fin n → Nat) (i : Fin n) (s : Local) : Prop :=
  (∀ v ∈ s.pending, TagPath uid v i) ∧
    (s.status = .chosen ∨ s.status = .reported → LCR.IsMaximum uid i)

def Safe (uid : Fin n → Nat) (s : Config n) : Prop :=
  (∀ i, NodeSafe uid i (node s i)) ∧
    ∀ e v, v ∈ queue s e → TagPath uid v e

private theorem incoming_safe (distinct : Function.Injective uid) {e : Fin n} {v : Nat} {s : Local}
    (safe : NodeSafe uid (advance e 1) s) (tag : TagPath uid v e) :
    NodeSafe uid (advance e 1) (incoming (uid (advance e 1)) v s) := by
  unfold incoming
  split
  · exact safe
  split
  next larger =>
    refine ⟨?_, safe.2⟩
    intro w member
    rcases List.mem_append.mp member with queued | added
    · exact safe.1 w queued
    · have same : w = v := List.mem_singleton.mp added
      exact same ▸ tag_advance tag larger
  split
  next same =>
    refine ⟨safe.1, ?_⟩
    intro _
    exact returning_is_maximum distinct (same.1.symm ▸ tag)
  · exact safe

private theorem initial_safe {s : Config n} (init : (network uid).initial s) : Safe uid s := by
  refine ⟨?_, ?_⟩
  · intro i
    have state : node s i = ⟨[uid i], .searching⟩ := init (.inl i)
    rw [state]
    refine ⟨fun v member => ?_, by simp⟩
    have same : v = uid i := List.mem_singleton.mp member
    exact same ▸ tag_origin uid i
  · intro e v member
    have empty : queue s e = [] := init (.inr e)
    simp [empty] at member

private theorem safe_after (distinct : Function.Injective uid) {s t : Config n} {a : Act n}
    (safe : Safe uid s) (step : (network uid).step s a t) : Safe uid t := by
  refine ⟨?_, ?_⟩
  · intro i
    by_cases other : i ≠ affectedNode a
    · rw [other_node step other]
      exact safe.1 i
    · have eq : i = affectedNode a := by simpa using other
      subst i
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | send e v =>
        change NodeSafe uid e (node t e)
        have sent := send_node step
        refine ⟨?_, ?_⟩
        · intro w m
          exact (safe.1 e).1 w (by rw [sent.2.1]; exact List.mem_cons_of_mem _ m)
        · rw [sent.2.2]
          exact (safe.1 e).2
      | receive e v =>
        change NodeSafe uid (advance e 1) (node t (advance e 1))
        rw [receive_node step]
        apply incoming_safe distinct (safe.1 _)
        exact safe.2 e v (by rw [receive_queue step]; exact List.mem_cons_self)
      | respond j u =>
        cases u
        change NodeSafe uid j (node t j)
        have replied := respond_node step
        rw [replied.2]
        exact ⟨(safe.1 j).1, fun _ => (safe.1 j).2 (Or.inl replied.1)⟩
      | stop j =>
        change NodeSafe uid j (node t j)
        rw [stop_node step]
        exact ⟨(safe.1 j).1, by simp⟩
  · intro e v m
    by_cases silent : messagesOn e a = false
    · rw [other_queue step silent] at m
      exact safe.2 e v m
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond | stop => simp [messagesOn] at silent
    | send d w =>
      have eq : d = e := by simpa [messagesOn] using silent
      subst d
      rw [send_queue step] at m
      rcases List.mem_append.mp m with old | added
      · exact safe.2 e v old
      · have same : v = w := List.mem_singleton.mp added
        have pending : w ∈ (node s e).pending := by
          rw [(send_node step).2.1]
          exact List.mem_cons_self
        exact same ▸ (safe.1 e).1 w pending
    | receive d w =>
      have eq : d = e := by simpa [messagesOn] using silent
      subst d
      exact safe.2 e v (by rw [receive_queue step]; exact List.mem_cons_of_mem _ m)

theorem ring_safe (distinct : Function.Injective uid) : (network uid).IsInvariant (Safe uid) :=
  Automaton.isInvariant_of_step (fun _ => initial_safe) (fun _ => safe_after distinct)

theorem announces_maximum (distinct : Function.Injective uid)
    {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {k : Nat} {i : Fin n} {t : Config n} (event : r.events.get? k = some (.respond i (), t)) :
    LCR.IsMaximum uid i := by
  have chosen := (respond_node (run.2 k (.respond i ()) t event)).1
  exact ((ring_safe distinct).stateAt run k).1 i |>.2 (Or.inl chosen)

/-- Every process announces at most once, even if a stop follows. -/
theorem announce_once {r : Path (Config n) (Act n)} (run : r.IsExecution (network uid))
    {j k : Nat} {i : Fin n} {s t : Config n}
    (first : r.events.get? j = some (.respond i (), s))
    (second : r.events.get? k = some (.respond i (), t)) : j = k := by
  have impossible {a b : Nat} {u v : Config n} (order : a < b)
      (early : r.events.get? a = some (.respond i (), u))
      (late : r.events.get? b = some (.respond i (), v)) : False := by
    let terminal (w : Config n) := (node w i).status = .reported ∨ (node w i).status = .stopped
    have after : terminal (r.stateAt (a + 1)) := by
      rw [Path.poststate early]
      exact Or.inl (congrArg Local.status (respond_node (run.2 _ _ _ early)).2)
    have stable {s' label t'} (move : (network uid).step s' label t') (hs : terminal s') :
        terminal t' := by
      rcases status_step i move with same | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨searching, _⟩
      · dsimp [terminal] at *
        rwa [same]
      · exact Or.inr h
      · exact Or.inl h
      · rcases hs with h | h <;> rw [h] at searching <;> cases searching
    have held := Path.preserves_from run.2 stable order after
    have other := (respond_node (run.2 _ _ _ late)).1
    rcases held with h | h <;> rw [h] at other <;> cases other
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact (impossible lt first second).elim
  · exact eq
  · exact (impossible gt second first).elim

end DistributedAlgorithms.AsyncLCR
