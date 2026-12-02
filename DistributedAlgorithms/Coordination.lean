import DistributedAlgorithms.Omission

namespace DistributedAlgorithms.Coordination
open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission

/-- The network contains exactly the two directed links between distinct nodes. -/
def TwoLinks {S M : Type} (p : Protocol 2 Bool S M) : Prop :=
  ∀ u v, p.edge u v = (u != v)

/-- Directed slots are ordered first by round, then 0→1 before 1→0. -/
def slot (t : Nat) (u v : Fin 2) : Nat :=
  2*t + if u = 0 ∧ v = 1 then 0 else 1

def cut (k : Nat) : Mask 2 := fun t u v => u != v && decide (slot t u v < k)
def reliable : Mask 2 := fun _ u v => u != v

theorem diagonal_delivery {S M : Type} (p : Protocol 2 Bool S M)
    (h : TwoLinks p) (m : Mask 2) (t : Nat) (s : Fin 2 → S) (v : Fin 2) :
    Omission.delivery p m t s v v = none := by
  simp [Omission.delivery, Synchronous.delivery, h v v]

/-- Identical masks through the previous round give identical configurations. -/
theorem mask_prefix {n : Nat} {S M : Type} (p : Protocol n Bool S M) (input : Fin n → Bool)
    (a b : Mask n) (t : Nat)
    (h : ∀ r, r < t → ∀ u v, a r u v = b r u v) :
    Omission.run p input a t = Omission.run p input b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun r hr => h r (by omega))
    change Omission.round p a t (Omission.run p input a t) = Omission.round p b t (Omission.run p input b t)
    rw [prev]
    funext v
    change p.update v _ _ = p.update v _ _
    congr 1
    funext u
    simp [Omission.delivery, h t (by omega) u v]

theorem reliable_eq_allOpen {S M : Type} (p : Protocol 2 Bool S M)
    (h : TwoLinks p) (input : Fin 2 → Bool) (t : Nat) :
    Omission.run p input reliable t = Omission.run p input allOpen t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Omission.round p reliable t (Omission.run p input reliable t) = Omission.round p allOpen t (Omission.run p input allOpen t)
    rw [ih]
    funext v
    change p.update v _ _ = p.update v _ _
    congr 1
    funext u
    by_cases e : u = v
    · subst u
      simp [diagonal_delivery p h]
    · simp [Omission.delivery, reliable, allOpen, e]

theorem cut_zero : cut 0 = allBlocked := by
  funext t u v
  simp [cut, allBlocked]

/-- With every delivery blocked, a process depends only on its own private input. -/
theorem blocked_locality {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (a b : Fin n → Bool) (v : Fin n) (h : a v = b v) (t : Nat) :
    Omission.run p a allBlocked t v = Omission.run p b allBlocked t v := by
  induction t with
  | zero => simp [Omission.run, h]
  | succ t ih => simp [Omission.run, Omission.round, Omission.delivery, allBlocked, ih]

def sender (k : Nat) : Fin 2 := if k % 2 = 0 then 0 else 1

theorem cuts_before (k t : Nat) (ht : t < k / 2) (u v : Fin 2) :
    cut (k+1) t u v = cut k t u v := by
  simp only [cut]
  congr 1
  simp only [slot]
  split <;> simp_all <;> omega

theorem cuts_sender_round (k : Nat) (u : Fin 2) :
    cut (k+1) (k/2) u (sender k) = cut k (k/2) u (sender k) := by
  have hu : u = 0 ∨ u = 1 := by
    have := u.isLt
    by_cases h : u.val = 0
    · left; apply Fin.ext; simpa using h
    · right; apply Fin.ext; simp; omega
  rcases hu with rfl | rfl <;>
    by_cases hk : k % 2 = 0 <;>
    simp [cut, sender, slot, hk] <;> omega

theorem cuts_after (k t : Nat) (ht : k/2 < t) (u v : Fin 2) :
    cut (k+1) t u v = false ∧ cut k t u v = false := by
  simp only [cut, slot, Bool.and_eq_false_iff]
  split <;> simp_all <;> omega

/-- Removing one slot preserves the full local history of that slot's sender. -/
theorem adjacent_cut_sender {S M : Type} (p : Protocol 2 Bool S M)
    (input : Fin 2 → Bool) (k t : Nat) :
    Omission.run p input (cut (k+1)) t (sender k) =
      Omission.run p input (cut k) t (sender k) := by
  by_cases ht : t ≤ k/2
  · have h := mask_prefix p input (cut (k+1)) (cut k) t
      (fun r hr u v => cuts_before k r (by omega) u v)
    exact congrFun h _
  · have base := mask_prefix p input (cut (k+1)) (cut k) (k/2)
      (fun r hr u v => cuts_before k r hr u v)
    have first : Omission.run p input (cut (k+1)) (k/2+1) (sender k) =
        Omission.run p input (cut k) (k/2+1) (sender k) := by
      simp only [Omission.run, Omission.round, base]
      congr 1
      funext u
      simp [Omission.delivery, cuts_sender_round]
    have later : ∀ d, Omission.run p input (cut (k+1)) (k/2+1+d) (sender k) =
        Omission.run p input (cut k) (k/2+1+d) (sender k) := by
      intro d
      induction d with
      | zero => simpa using first
      | succ d ih =>
        change p.update (sender k) (Omission.run p input (cut (k+1)) (k/2+1+d) (sender k))
          (fun u => Omission.delivery p (cut (k+1)) (k/2+1+d) (Omission.run p input (cut (k+1)) (k/2+1+d)) u (sender k)) =
          p.update (sender k) (Omission.run p input (cut k) (k/2+1+d) (sender k))
          (fun u => Omission.delivery p (cut k) (k/2+1+d) (Omission.run p input (cut k) (k/2+1+d)) u (sender k))
        rw [ih]
        congr 1
        funext u
        have h := cuts_after k (k/2+1+d) (by omega) u (sender k)
        simp [Omission.delivery, h.1, h.2]
    have h := later (t-(k/2+1))
    have : k/2+1+(t-(k/2+1)) = t := by omega
    simpa [this] using h

theorem cut_reliable_before (T t : Nat) (ht : t < T) (u v : Fin 2) :
    cut (2*T) t u v = reliable t u v := by
  simp only [cut, reliable, slot]
  split <;> simp_all <;> omega

/-- Decisions are local observations; once emitted they cannot be retracted. -/
structure Solution {S M : Type} (p : Protocol 2 Bool S M)
    (out : Fin 2 → S → Option Bool) : Prop where
  topology : TwoLinks p
  persistent : ∀ input mask v t u b, t ≤ u →
    out v (Omission.run p input mask t v) = some b →
    out v (Omission.run p input mask u v) = some b
  terminates : ∀ input mask v, ∃ t b, out v (Omission.run p input mask t v) = some b
  agreement : ∀ input mask v w t u b c,
    out v (Omission.run p input mask t v) = some b →
    out w (Omission.run p input mask u w) = some c → b = c
  zero_valid : ∀ mask v t b, out v (Omission.run p (fun _ => false) mask t v) = some b → b = false
  one_valid : ∀ v t b, out v (Omission.run p (fun _ => true) allOpen t v) = some b → b = true

theorem no_deterministic_agreement {S M : Type} (p : Protocol 2 Bool S M)
    (out : Fin 2 → S → Option Bool) : ¬ Solution p out := by
  intro sol
  let ones : Fin 2 → Bool := fun _ => true
  obtain ⟨t0, b0, h0⟩ := sol.terminates ones allOpen 0
  obtain ⟨t1, b1, h1⟩ := sol.terminates ones allOpen 1
  have hb0 : b0 = true := sol.one_valid 0 t0 b0 h0
  have hb1 : b1 = true := sol.one_valid 1 t1 b1 h1
  subst b0; subst b1
  let T := max t0 t1
  -- Persistence lets the two initial witnesses share one finite cutoff. Cross-time
  -- agreement means no later part of the proof needs a common decision time.
  have d0 := sol.persistent ones allOpen 0 t0 T true (Nat.le_max_left _ _) h0
  have d1 := sol.persistent ones allOpen 1 t1 T true (Nat.le_max_right _ _) h1
  have full : Omission.run p ones (cut (2*T)) T = Omission.run p ones allOpen T := by
    rw [mask_prefix p ones (cut (2*T)) reliable T (fun r hr u v => cut_reliable_before T r hr u v)]
    exact reliable_eq_allOpen p sol.topology ones T
  have initial : ∀ v, ∃ t, out v (Omission.run p ones (cut (2*T)) t v) = some true := by
    intro v
    have hv : v = 0 ∨ v = 1 := by
      have := v.isLt
      by_cases h : v.val = 0
      · left; apply Fin.ext; simpa using h
      · right; apply Fin.ext; simp; omega
    rcases hv with rfl | rfl
    · exact ⟨T, by simpa [full] using d0⟩
    · exact ⟨T, by simpa [full] using d1⟩
  have descend : ∀ n, (∀ v, ∃ t, out v (Omission.run p ones (cut n) t v) = some true) →
      ∀ v, ∃ t, out v (Omission.run p ones (cut 0) t v) = some true := by
    intro n
    induction n with
    | zero => intro h; exact h
    | succ n ih =>
      intro h
      apply ih
      obtain ⟨t, ht⟩ := h (sender n)
      have known : out (sender n) (Omission.run p ones (cut n) t (sender n)) = some true := by
        rw [← adjacent_cut_sender p ones n t]
        exact ht
      intro v
      obtain ⟨u, b, hu⟩ := sol.terminates ones (cut n) v
      have eq : true = b := sol.agreement ones (cut n) (sender n) v t u true b known hu
      subst b
      exact ⟨u, hu⟩
  have blocked := descend (2*T) initial
  simp only [cut_zero] at blocked
  let mixed : Fin 2 → Bool := fun v => if v = 0 then true else false
  obtain ⟨t, ht⟩ := blocked 0
  have mixed0 : out 0 (Omission.run p mixed allBlocked t 0) = some true := by
    rw [← blocked_locality p ones mixed 0 (by simp [ones, mixed]) t]
    exact ht
  obtain ⟨u, b, hu⟩ := sol.terminates mixed allBlocked 1
  have eq : true = b := sol.agreement mixed allBlocked 0 1 t u true b mixed0 hu
  subst b
  have zero1 : out 1 (Omission.run p (fun _ => false) allBlocked u 1) = some true := by
    rw [← blocked_locality p mixed (fun _ => false) 1 (by simp [mixed]) u]
    exact hu
  have impossible := sol.zero_valid allBlocked 1 u true zero1
  contradiction

end DistributedAlgorithms.Coordination
