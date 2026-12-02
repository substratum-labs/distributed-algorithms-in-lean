import DistributedAlgorithms.Coordination

namespace DistributedAlgorithms.NetworkCoordination
open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission

structure DecisionProperties {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) : Prop where
  persistent : ∀ input mask v t u b, t ≤ u →
    out v (Omission.run p input mask t v) = some b →
    out v (Omission.run p input mask u v) = some b
  terminates : ∀ input mask v, ∃ t b, out v (Omission.run p input mask t v) = some b
  agreement : ∀ input mask v w t u b c,
    out v (Omission.run p input mask t v) = some b →
    out w (Omission.run p input mask u w) = some c → b = c
  zero_valid : ∀ mask v t b, out v (Omission.run p (fun _ => false) mask t v) = some b → b = false
  one_valid : ∀ v t b, out v (Omission.run p (fun _ => true) allOpen t v) = some b → b = true

theorem of_two_solution {S M : Type} {p : Protocol 2 Bool S M} {out : Fin 2 → S → Option Bool}
    (s : Coordination.Solution p out) : DecisionProperties p out :=
  ⟨s.persistent, s.terminates, s.agreement, s.zero_valid, s.one_valid⟩

def roundPrefix {n : Nat} (h : Nat) : Mask n := fun t _ _ => decide (t < h)
def midpoint {n : Nat} (h : Nat) (a : Fin n) : Mask n :=
  fun t _ v => decide (t < h ∨ t = h ∧ v = a)

/-- A matching inbound boundary and empty later inboxes preserve a local history. -/
theorem local_history {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (x y : Mask n) (h : Nat) (v : Fin n)
    (before : ∀ r, r < h → ∀ u w, x r u w = y r u w)
    (boundary : ∀ u, x h u v = y h u v)
    (after : ∀ r, h < r → ∀ u, x r u v = false ∧ y r u v = false)
    (t : Nat) : Omission.run p input x t v = Omission.run p input y t v := by
  by_cases ht : t ≤ h
  · exact congrFun (Coordination.mask_prefix p input x y t (fun r hr => before r (by omega))) v
  · have base := Coordination.mask_prefix p input x y h before
    have first : Omission.run p input x (h+1) v = Omission.run p input y (h+1) v := by
      simp only [Omission.run, Omission.round, base]
      congr 1
      funext u
      simp [Omission.delivery, boundary]
    have later : ∀ d, Omission.run p input x (h+1+d) v = Omission.run p input y (h+1+d) v := by
      intro d
      induction d with
      | zero => simpa using first
      | succ d ih =>
        change p.update v (Omission.run p input x (h+1+d) v)
          (fun u => Omission.delivery p x (h+1+d) (Omission.run p input x (h+1+d)) u v) =
          p.update v (Omission.run p input y (h+1+d) v)
          (fun u => Omission.delivery p y (h+1+d) (Omission.run p input y (h+1+d)) u v)
        rw [ih]
        congr 1
        funext u
        have hh := after (h+1+d) (by omega) u
        simp [Omission.delivery, hh.1, hh.2]
    have hh := later (t-(h+1))
    have eq : h+1+(t-(h+1)) = t := by omega
    simpa [eq] using hh

theorem first_edit {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (h : Nat) (a : Fin n) (t : Nat) :
    Omission.run p input (roundPrefix (h+1)) t a = Omission.run p input (midpoint h a) t a := by
  apply local_history p input _ _ h a
  · intro r hr u v; simp [roundPrefix, midpoint, hr, show r < h+1 by omega]
  · intro u; simp [roundPrefix, midpoint]
  · intro r hr u; simp [roundPrefix, midpoint, show ¬ r < h+1 by omega, show ¬ r < h by omega, show r ≠ h by omega]

theorem second_edit {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (h : Nat) (a b : Fin n) (hab : a ≠ b) (t : Nat) :
    Omission.run p input (midpoint h a) t b = Omission.run p input (roundPrefix h) t b := by
  apply local_history p input _ _ h b
  · intro r hr u v; simp [roundPrefix, midpoint, hr]
  · intro u; simp [roundPrefix, midpoint, Ne.symm hab]
  · intro r hr u; simp [roundPrefix, midpoint, show ¬ r < h by omega, show r ≠ h by omega]

theorem no_agreement_of_distinct {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) (a b : Fin n) (hab : a ≠ b) : ¬ DecisionProperties p out := by
  intro sol
  let ones : Fin n → Bool := fun _ => true
  obtain ⟨T, z, hz⟩ := sol.terminates ones allOpen a
  have ztrue : z = true := sol.one_valid a T z hz
  subst z
  have full := Coordination.mask_prefix p ones (roundPrefix T) allOpen T
    (fun r hr u v => by simp [roundPrefix, allOpen, hr])
  have initial : out a (Omission.run p ones (roundPrefix T) T a) = some true := by
    simpa [full] using hz
  have descend : ∀ h, (∃ t, out a (Omission.run p ones (roundPrefix h) t a) = some true) →
      ∃ t, out a (Omission.run p ones (roundPrefix 0) t a) = some true := by
    intro h
    induction h with
    | zero => exact id
    | succ h ih =>
      rintro ⟨t, ht⟩
      have da : out a (Omission.run p ones (midpoint h a) t a) = some true := by
        rw [← first_edit p ones h a t]; exact ht
      obtain ⟨u, c, dc⟩ := sol.terminates ones (midpoint h a) b
      have hc : true = c := sol.agreement ones (midpoint h a) a b t u true c da dc
      subst c
      have db : out b (Omission.run p ones (roundPrefix h) u b) = some true := by
        rw [← second_edit p ones h a b hab u]; exact dc
      obtain ⟨v, c, dv⟩ := sol.terminates ones (roundPrefix h) a
      have hc : true = c := sol.agreement ones (roundPrefix h) b a u v true c db dv
      subst c
      exact ih ⟨v, dv⟩
  obtain ⟨t, ht⟩ := descend T ⟨T, initial⟩
  have blocked : roundPrefix (n := n) 0 = allBlocked := by funext r u v; simp [roundPrefix, allBlocked]
  rw [blocked] at ht
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have da : out a (Omission.run p mixed allBlocked t a) = some true := by
    rw [← Coordination.blocked_locality p ones mixed a (by simp [ones, mixed]) t]; exact ht
  obtain ⟨u, c, dc⟩ := sol.terminates mixed allBlocked b
  have hc : true = c := sol.agreement mixed allBlocked a b t u true c da dc
  subst c
  have dz : out b (Omission.run p (fun _ => false) allBlocked u b) = some true := by
    rw [← Coordination.blocked_locality p mixed (fun _ => false) b (by simp [mixed, Ne.symm hab]) u]; exact dc
  have := sol.zero_valid allBlocked b u true dz
  contradiction

theorem no_agreement_of_two_le {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) (hn : 2 ≤ n) : ¬ DecisionProperties p out := by
  apply no_agreement_of_distinct p out ⟨0, by omega⟩ ⟨1, by omega⟩
  intro h
  have := congrArg Fin.val h
  simp at this

/-- The singleton immediately observes its own input and retains it forever. -/
def singletonProtocol (edge : Fin 1 → Fin 1 → Bool) : Protocol 1 Bool Bool Unit where
  edge := edge
  init := fun _ x => x
  send := fun _ _ _ => none
  update := fun _ x _ => x

def singletonOutput (_ : Fin 1) (s : Bool) : Option Bool := some s

theorem singleton_run (edge : Fin 1 → Fin 1 → Bool) (input : Fin 1 → Bool)
    (mask : Mask 1) (t : Nat) (v : Fin 1) :
    Omission.run (singletonProtocol edge) input mask t v = input v := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Omission.run, Omission.round, singletonProtocol] using ih

theorem singleton_satisfies (edge : Fin 1 → Fin 1 → Bool) :
    DecisionProperties (singletonProtocol edge) singletonOutput := by
  constructor
  · intro input mask v t u b _ ht
    simpa [singletonOutput, singleton_run] using ht
  · intro input mask v
    exact ⟨0, input v, rfl⟩
  · intro input mask v w t u b c hb hc
    have hvw : v = w := Subsingleton.elim _ _
    simp only [singletonOutput, singleton_run, Option.some.injEq] at hb hc
    rw [← hb, ← hc, hvw]
  · intro mask v t b hb
    simpa [singletonOutput, singleton_run] using hb.symm
  · intro v t b hb
    simpa [singletonOutput, singleton_run] using hb.symm

end DistributedAlgorithms.NetworkCoordination
