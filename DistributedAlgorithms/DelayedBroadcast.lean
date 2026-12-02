import DistributedAlgorithms.ConsistentBroadcast

namespace DistributedAlgorithms.ConsistentBroadcast

/-- A faulty origin initially reaches only process 1, then sends a single
    matching ECHO to process 2 in absolute round delay+3. -/
def postponed (delay : Nat) : Execution 4 Nat where
  good p := p != 0
  tag := ⟨0,1,7⟩
  initiated := false
  faulty t p q := if p≠0 then [] else
    if t=1 ∧ q=1 then [.init ⟨0,1,7⟩]
    else if t=delay+3 ∧ q=2 then [.echo ⟨0,1,7⟩] else []

private def waiting : State 4 :=
  ⟨fun p => p==1,fun _ p => p==1,fun _ => false⟩

private theorem state_eq (s t : State n)
    (a : ∀ p,s.echoed p=t.echoed p) (b : ∀ q p,s.seen q p=t.seen q p)
    (c : ∀ q,s.accepted q=t.accepted q) : s=t := by
  have h₁ := funext a
  have h₂ := funext fun q => funext (b q)
  have h₃ := funext c
  cases s; cases t; congr

private theorem first_echo (d : Nat) : run (postponed d) 1 1 = waiting := by
  apply state_eq <;> simp [run,step,emit,echoPort,gotInit,postponed,waiting] <;> decide

private theorem still_waiting (d k : Nat) (early : k≤d) :
    run (postponed d) 1 (k+1) = waiting := by
  induction k with
  | zero => exact first_echo d
  | succ k ih =>
    rw [run,ih (by omega)]
    have before : 1+(k+1)≠d+2 := by omega
    apply state_eq <;> simp [step,emit,echoPort,postponed,waiting,before] <;> decide

private theorem release (d : Nat) :
    run (postponed d) 1 (d+2) = run (postponed 0) 1 2 := by
  rw [run,still_waiting d d (Nat.le_refl _)]
  change step _ 1 (d+1) waiting = step _ 1 1 (run (postponed 0) 1 1)
  rw [first_echo]
  apply state_eq <;> simp [step,emit,echoPort,postponed,waiting,
    show 1+(d+1)=d+2 by omega]

private theorem after_release (d : Nat) :
    run (postponed d) 1 (d+3) = run (postponed 0) 1 3 := by
  rw [run,release]
  change step _ 1 (d+2) _ = step _ 1 2 _
  apply state_eq <;> simp [step,emit,echoPort,postponed]

/-- Exercise 6.25. Regardless of the requested delay, a selective faulty
    origin can leave even the first acceptance until strictly after that delay. -/
theorem arbitrarily_late (d : Nat) :
    (∀ q : Fin 4, ∀ t ≤ d+3, acceptedBy (postponed d) 1 t q=false) ∧
    acceptedBy (postponed d) 1 (d+4) 2=true ∧
    acceptedBy (postponed d) 1 (d+4) 1=false ∧
    (∀ q : Fin 4, acceptedBy (postponed d) 1 (d+5) q=true) := by
  constructor
  · intro q t bound
    cases t with
    | zero => rfl
    | succ t =>
      change (if 1≤t+1 then (run (postponed d) 1 ((t+1)-1)).accepted q else false) = false
      simp only [Nat.le_add_left 1 t,Nat.add_sub_cancel,↓reduceIte]
      cases t with
      | zero => rfl
      | succ k =>
        by_cases past : k≤d
        · rw [still_waiting d k past]; rfl
        · have eq : k+1=d+2 := by omega
          rw [eq,release]
          exact (by decide : ∀ p : Fin 4, (run (postponed 0) 1 2).accepted p=false) q
  · have accepted : acceptedBy (postponed d) 1 (d+4) 2=true := by
      unfold acceptedBy
      change (if 1≤d+4 then (run (postponed d) 1 (d+4-1)).accepted 2 else false)=true
      simp only [show 1≤d+4 by omega,↓reduceIte,show d+4-1=d+3 by omega,after_release]
      decide
    have pending : acceptedBy (postponed d) 1 (d+4) 1=false := by
      change (if 1≤d+4 then (run (postponed d) 1 (d+4-1)).accepted 1 else false)=false
      simp only [show 1≤d+4 by omega,↓reduceIte,show d+4-1=d+3 by omega,after_release]
      decide
    exact ⟨accepted,pending,fun q => relay_by_next (postponed d) 1 (d+4) (by decide)
      (by decide : count (fun p : Fin 4 => !(p != 0)) ≤ 1) 2 accepted q⟩
end DistributedAlgorithms.ConsistentBroadcast
