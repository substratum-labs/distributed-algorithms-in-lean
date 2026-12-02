import DistributedAlgorithms.StoppingAgreement
namespace DistributedAlgorithms.StoppingTree
open StoppingConsensus
variable {n : Nat} {V : Type} [DecidableEq V]

def FirstAt (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (a : V) (t : Nat) (q : Fin n) : Prop :=
  a ∈ run x s g t q ∧ ∀ d < t, a ∉ run x s g d q

private theorem persists (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (a : V) (q : Fin n)
    {k t} (le : k ≤ t) (mem : a ∈ run x s g k q) : a ∈ run x s g t q := by
  induction le with
  | refl => exact mem
  | step _ ih => exact retains _ _ _ _ _ _ ih

private theorem earlierLive {s : Schedule n} {t q} (liveQ : live s (t+1) q = true) :
    live s t q = true := by cases e : s q <;> simp_all [live] <;> omega

private theorem earlierSent {s : Schedule n} {g : PartialSends n} {t p q}
    (sent : emitted s g (t+1) p q = true) : emitted s g t p q = true := by
  by_cases eq : p=q
  · subst p; simp [no_self_send] at sent
  · cases st : s p with
    | none => simp [emitted,st,eq]
    | some k =>
      have le : t+1 ≤ k := by
        by_cases past : k < t+1
        · have h := silent_after_crash s g p q k (t+1) st past; simp_all
        · omega
      simp [emitted,st,eq,show t < k by omega]

private theorem first_source (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (a : V) (t : Nat) (q : Fin n)
    (alive : live s (t+1) q = true) (fresh : FirstAt x s g a (t+1) q) :
    ∃ p, emitted s g t p q = true ∧ live s t p = true ∧ FirstAt x s g a t p := by
  have old := fresh.2 t (by omega)
  have rc := (received_iff x s g t q alive a).mp fresh.1
  rcases rc with prior | ⟨p,sent,mem⟩
  · exact False.elim (old prior)
  refine ⟨p,sent,?_,mem,?_⟩
  · cases hs : s p with
    | none => simp [live,hs]
    | some k =>
      by_cases past : k<t
      · have h := silent_after_crash s g p q k t hs past; simp_all
      · simp [live,hs,show t≤k by omega]
  · intro d lt seen
    cases t with
    | zero => omega
    | succ t =>
      have packet := persists x s g a p (show d≤t by omega) seen
      exact old ((received_iff x s g t q (earlierLive alive) a).mpr (.inr ⟨p,earlierSent sent,packet⟩))

/-- Consecutive real full-set transmissions; the label records senders. -/
inductive Route (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (a : V) :
    Nat → Fin n → List (Fin n) → Prop where
  | start (p) : x p = a → Route x s g a 0 p []
  | step {t p q path} : Route x s g a t p path → emitted s g t p q = true →
      live s (t+1) q = true → p ∉ path → Route x s g a (t+1) q (path ++ [p])

/-- A first arrival has a simple consecutive route with strictly earlier first arrivals. -/
theorem first_route (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (a : V) (t : Nat) (q : Fin n) (alive : live s t q = true) (fresh : FirstAt x s g a t q) :
    ∃ path, Route x s g a t q path ∧ path.length = t ∧ path.Nodup ∧ q ∉ path ∧
      ∀ p ∈ path, ∃ d < t, FirstAt x s g a d p := by
  induction t generalizing q with
  | zero =>
    have own : x q = a := by simpa [run, eq_comm] using fresh.1
    exact ⟨[],.start q own,rfl,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨p,sent,lp,fp⟩ := first_source x s g a t q alive fresh
    obtain ⟨path,route,length,nd,notIn,older⟩ := ih p lp fp
    have hist (v) (hv : v ∈ path++[p]) : ∃ d < t+1, FirstAt x s g a d v := by
      rcases List.mem_append.mp hv with old | last
      · obtain ⟨d,lt,fd⟩ := older v old
        exact ⟨d,by omega,fd⟩
      · obtain rfl : v=p := by simpa using last
        exact ⟨t,by omega,fp⟩
    refine ⟨path++[p], .step route sent alive notIn,by simp [length],?_,?_,hist⟩
    · exact List.nodup_append.mpr ⟨nd,by simp,by
        intro u hu v hv eq
        have h : v = p := by simpa using hv
        exact notIn ((eq.trans h) ▸ hu)⟩
    · intro h
      obtain ⟨d,lt,fd⟩ := hist q h
      exact fresh.2 d lt fd.1

end DistributedAlgorithms.StoppingTree
