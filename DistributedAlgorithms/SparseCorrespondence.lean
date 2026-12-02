import DistributedAlgorithms.SparseStopping

namespace DistributedAlgorithms.SparseStopping
open StoppingConsensus
variable {n : Nat} {V : Type} [DecidableEq V]
variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

private abbrev inbox (t : Nat) (v : Fin n) := fun u => SparseStopping.packet s g t (payload x s g f t) u v

private theorem step_alive (t : Nat) (v : Fin n) (h : live s (t+1) v = true) :
    SparseStopping.run x s g f (t+1) v = install (x v) t (SparseStopping.run x s g f t v) (inbox x s g f t v) := by
  simp only [SparseStopping.run,h,ite_true]; rfl

private theorem was_alive {v : Fin n} {t} (h : live s (t+1) v = true) : live s t v = true := by
  cases e : s v <;> simp_all [live] <;> omega

private theorem sending_alive {t u v} (h : emitted s g t u v = true) : live s t u = true := by
  cases e : s u with
  | none => simp [live,e]
  | some d =>
    by_cases past : d<t
    · have := silent_after_crash s g u v d t e past; simp_all
    · simp [live,e,Nat.le_of_not_gt past]

private theorem inherited_none {t v} (h : (SparseStopping.run x s g f (t+1) v).witness = none) :
    (SparseStopping.run x s g f t v).witness = none := by
  cases old : (SparseStopping.run x s g f t v).witness with
  | none => rfl
  | some a =>
    have eq := run_retains x s g f t v a old
    change (SparseStopping.run x s g f (t+1) v).witness = none at h
    rw [eq,old] at h
    contradiction

private theorem receipt_not_different {t u v a} (alive : live s (t+1) v = true)
    (noneYet : (SparseStopping.run x s g f (t+1) v).witness = none) (receipt : inbox x s g f t v u = some a) : a = x v := by
  by_cases eq : a=x v
  · exact eq
  · have hit := install_receipt_conflict (x v) t (SparseStopping.run x s g f t v) _ u a receipt eq
    rw [← step_alive x s g f t v alive,noneYet] at hit
    contradiction

theorem witness_in_full {t v a} (h : (SparseStopping.run x s g f t v).witness = some a) :
    a ≠ x v ∧ a ∈ StoppingConsensus.run x s g t v := by
  induction t generalizing v a with
  | zero => contradiction
  | succ t ih =>
    cases old : (SparseStopping.run x s g f t v).witness with
    | some b =>
      have he := run_retains x s g f t v b old
      change (SparseStopping.run x s g f (t+1) v).witness = some a at h
      rw [he,old] at h
      obtain rfl := Option.some.inj h
      have seen := ih old
      exact ⟨seen.1,retains _ _ _ _ _ _ seen.2⟩
    | none =>
      by_cases alive : live s (t+1) v = true
      · rw [step_alive x s g f t v alive] at h
        simp only [install,old] at h
        cases choice : firstDifferent (x v) (inbox x s g f t v) with
        | none => simp [choice,old] at h
        | some b =>
          simp only [choice,Option.some.injEq] at h
          subst b
          obtain ⟨u,_,got⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some choice)
          have mem : a ∈ StoppingConsensus.run x s g t u := by
            unfold inbox packet at got
            split at got
            · unfold payload localPayload at got
              split at got
              · split at got
                · exact Option.some.inj got ▸ retains_input x s g t u
                · split at got
                  · exact (ih got).2
                  · contradiction
              · contradiction
            · contradiction
          have send : emitted s g t u v = true := by
            cases hg : emitted s g t u v <;> simp_all [inbox,packet]
          exact ⟨firstDifferent_ne _ _ _ choice,(received_iff _ _ _ _ _ alive _).mpr (.inr ⟨u,send,mem⟩)⟩
      · change (SparseStopping.run x s g f (t+1) v).witness = some a at h
        have he : SparseStopping.run x s g f (t+1) v = SparseStopping.run x s g f t v := by simp [SparseStopping.run,alive]
        rw [he] at h
        rw [old] at h
        contradiction

/-- A witness remembered at time t came from one specific prior inbox and
has a recorded installation round; stale or fabricated witnesses cannot appear. -/
theorem witness_origin (t : Nat) (v : Fin n) (a : V) (stored : (SparseStopping.run x s g f t v).witness = some a) :
    ∃ h < t, ∃ u, (SparseStopping.run x s g f t v).arrival = some h ∧
      SparseStopping.packet s g h (payload x s g f h) u v = some a := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    cases old : (SparseStopping.run x s g f t v).witness with
    | some b =>
      have same := run_retains x s g f t v b old
      rw [same,old] at stored
      obtain rfl := Option.some.inj stored
      obtain ⟨h,lt,u,arrival,received⟩ := ih old
      exact ⟨h,by omega,u,same.symm ▸ arrival,received⟩
    | none =>
      by_cases alive : live s (t+1) v = true
      · rw [step_alive x s g f t v alive] at stored ⊢
        simp only [install,old] at stored ⊢
        cases choice : firstDifferent (x v) (inbox x s g f t v) with
        | none => simp [choice,old] at stored
        | some b =>
          simp only [choice,Option.some.injEq] at stored; subst b
          obtain ⟨u,_,got⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some choice)
          exact ⟨t,by omega,u,rfl,got⟩
      · have same : SparseStopping.run x s g f (t+1) v = SparseStopping.run x s g f t v := by
          simp [SparseStopping.run,alive]
        rw [same,old] at stored; contradiction

private theorem newly_armed {t v a} (alive : live s (t+1) v = true)
    (old : (SparseStopping.run x s g f t v).witness = none)
    (new : (SparseStopping.run x s g f (t+1) v).witness = some a) :
    (SparseStopping.run x s g f (t+1) v).arrival.map (·+1) = some (t+1) := by
  rw [step_alive x s g f t v alive] at new ⊢
  simp only [install,old] at new ⊢
  cases choice : firstDifferent (x v) (inbox x s g f t v) with
  | none => simp [choice,old] at new
  | some => simp

/-- If q has seen no conflict, every other live process has q's input and any
witness it holds is still due to be sent in the current round. -/
theorem pending_among_survivors (t : Nat) (q : Fin n) (started : 0<t) (time : t ≤ f+1)
    (aliveQ : live s t q = true) (quiet : (SparseStopping.run x s g f t q).witness = none) :
    ∀ p, live s t p = true → x p = x q ∧
      ∀ a, (SparseStopping.run x s g f t p).witness = some a →
        (SparseStopping.run x s g f t p).arrival.map (·+1) = some t := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro p aliveP
    by_cases same : p=q
    · subst p; exact ⟨rfl,fun a ha => by rw [quiet] at ha; contradiction⟩
    cases t with
    | zero =>
      have own := own_delivery x s g f p q aliveP same
      exact ⟨receipt_not_different x s g f aliveQ quiet own,
        fun _ ha => newly_armed x s g f aliveP rfl ha⟩
    | succ t =>
      have prev := ih (by omega) (by omega) (was_alive s aliveQ)
        (inherited_none x s g f quiet) p (was_alive s aliveP)
      have old : (SparseStopping.run x s g f (t+1) p).witness = none := by
        cases h : (SparseStopping.run x s g f (t+1) p).witness with
        | none => rfl
        | some a =>
          have sent := witness_delivery x s g f (t+1) p q a aliveP same (by omega) (by omega) (prev.2 a h) h
          have equal := receipt_not_different x s g f aliveQ quiet sent
          exact False.elim ((witness_in_full x s g f h).1 (equal.trans prev.1.symm))
      exact ⟨prev.1,fun _ ha => newly_armed x s g f aliveP old ha⟩

/-- A surviving receiver with no sparse witness cannot have a different value
in the full-set execution under the same port omissions. -/
theorem quiet_only_own (t : Nat) (q : Fin n) (time : t ≤ f+1) (alive : live s t q = true)
    (quiet : (SparseStopping.run x s g f t q).witness = none) :
    ∀ a ∈ StoppingConsensus.run x s g t q, a = x q := by
  induction t generalizing q with
  | zero => simp [StoppingConsensus.run]
  | succ t ih =>
    have oldQ := inherited_none x s g f quiet
    have stayed := ih q (by omega) (was_alive s alive) oldQ
    intro a ha
    rcases (received_iff _ _ _ _ _ alive _).mp ha with old | ⟨p,send,incoming⟩
    · exact stayed a old
    · have oldP := sending_alive s g send
      cases t with
      | zero =>
        have packet0 : inbox x s g f 0 q p = some (x p) := by
          rw [inbox,packet_eq_payload_of_emitted s g _ _ _ _ send,initial_payload]
        have original : a = x p := by simpa [StoppingConsensus.run] using incoming
        exact original.trans (receipt_not_different x s g f alive quiet packet0)
      | succ t =>
        have prev := pending_among_survivors x s g f _ q (by omega) (by omega)
          (was_alive s alive) oldQ p oldP
        cases hp : (SparseStopping.run x s g f (t+1) p).witness with
        | none => exact (ih p (by omega) oldP hp a incoming).trans prev.1
        | some w =>
          have got : inbox x s g f (t+1) q p = some w := by
            rw [inbox,packet_eq_payload_of_emitted s g _ _ _ _ send]
            simp only [payload,localPayload,show t+1 < f+1 by omega,ite_true,Nat.succ_ne_zero,ite_false]
            rw [prev.2 w hp]; simpa only [ite_true] using hp
          have eq := receipt_not_different x s g f alive quiet got
          exact False.elim ((witness_in_full x s g f hp).1 (eq.trans prev.1.symm))

private theorem choose_conflict (d : V) (xs : List V) (a b : V) (ma : a ∈ xs) (mb : b ∈ xs) (ne : a ≠ b) :
    decideValue d xs = d := by
  cases xs with
  | nil => contradiction
  | cons h rest =>
    by_cases all : rest.all (· == h) = true
    · have equal (v : V) (mem : v ∈ h :: rest) : v = h := by
        rcases List.mem_cons.mp mem with eq | m
        · exact eq
        · simpa using List.all_eq_true.mp all v m
      exact False.elim (ne ((equal _ ma).trans (equal _ mb).symm))
    · simp [decideValue,all]

/-- Every survivor, at every boundary through the deadline, would make the
same choice as the full-set protocol on exactly the same crash pattern. -/
theorem choice_matches_full (d : V) (t : Nat) (v : Fin n) (time : t ≤ f+1) (alive : live s t v = true) :
    (if (SparseStopping.run x s g f t v).witness.isSome then d else x v) =
      decideValue d (StoppingConsensus.run x s g t v) := by
  have mem := retains_input x s g t v
  cases old : (SparseStopping.run x s g f t v).witness with
  | none =>
    have only := quiet_only_own x s g f t v time alive old
    have eq (a : V) : a ∈ StoppingConsensus.run x s g t v ↔ a ∈ [x v] := by
      simpa only [List.mem_singleton] using
        (show a ∈ StoppingConsensus.run x s g t v ↔ a=x v from ⟨only a,fun h => h.symm ▸ mem⟩)
    rw [decideValue_ext d eq]; simp [decideValue]
  | some w =>
    have pair := witness_in_full x s g f old
    simp [choose_conflict d _ w (x v) pair.2 mem pair.1]

theorem decision_matches_full (d : V) (v : Fin n) :
    SparseStopping.decision x s g d f v = StoppingConsensus.decision x s g d f v := by
  cases alive : live s (f+1) v <;> simp only [SparseStopping.decision,StoppingConsensus.decision,alive,
    Bool.false_eq_true,ite_false,ite_true,Option.some.injEq]
  exact choice_matches_full x s g f d _ v (Nat.le_refl _) alive

theorem agreement (d : V) (budget : (events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : SparseStopping.decision x s g d f u = some a) (dv : SparseStopping.decision x s g d f v = some b) : a=b := by
  rw [decision_matches_full] at du dv
  exact StoppingConsensus.agreement x s g d f budget u v a b du dv

theorem unanimous_validity (d val : V) (all : ∀ v, x v = val) (v : Fin n) (alive : live s (f+1) v = true) :
    SparseStopping.decision x s g d f v = some val := by
  rw [decision_matches_full]
  exact StoppingConsensus.unanimous_validity x s g d val all f v alive

theorem termination (d : V) (v : Fin n) (safe : s v = none) :
    ∃ a, SparseStopping.decision x s g d f v = some a := by
  rw [decision_matches_full]
  obtain ⟨a,ha⟩ := StoppingConsensus.termination x s g d f v safe
  exact ⟨a,by simpa [StoppingConsensus.observe] using ha (f+1) (Nat.le_refl _)⟩

/-- Observe the single decision boundary at all later times. -/
def observe (d : V) (t : Nat) (v : Fin n) : Option V :=
  if f+1 ≤ t then SparseStopping.decision x s g d f v else none

theorem observation_matches_full (d : V) (t : Nat) (v : Fin n) :
    observe x s g f d t v = StoppingConsensus.observe x s g d f t v := by
  simp only [observe,StoppingConsensus.observe,decision_matches_full]

end DistributedAlgorithms.SparseStopping
