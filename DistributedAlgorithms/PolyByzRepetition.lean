import DistributedAlgorithms.PolyByzAccounting

namespace DistributedAlgorithms.PolyByz
open ConsistentBroadcast
variable {n : Nat}

/-- Faulty origins initiate their own tag at every valid odd round. All honest
    inputs are zero and the faulty ports send no matching ECHOs. -/
def repeatedOrigins (good : Fin n → Bool) : Network n where
  good := good
  input _ := false
  faulty t p _ := if t % 2 = 1 then [.init ⟨p,t,()⟩] else []

private theorem repeated_echo (good : Fin n → Bool) (f s : Nat) (p : Fin n) (bad : good p=false)
    (q : Fin n) (gq : good q=true) (k : Nat) (enough : 1≤k) :
    (run (instanceFor (repeatedOrigins good) (s,fired (repeatedOrigins good) f s) p) f k).echoed q=true := by
  let e := instanceFor (repeatedOrigins good) (s,fired (repeatedOrigins good) f s) p
  have init : gotInit e q=true := by simp [e,gotInit,instanceFor,repeatedOrigins,bad,Nat.add_mod]
  change (run e f k).echoed q=true
  induction enough with
  | refl =>
    change false || emit e f 0 (run e f 0) q = true
    have honest : e.good q=true := gq
    simp [emit,honest,init,run]
  | step _ ih => simp [run,step,ih]

/-- Exact per-stage contribution at the deadline: every bad origin, and only
    those origins, induces one ECHO multicast from every honest process. -/
theorem repeated_tag_cost (good : Fin n → Bool) (f s : Nat) (size : 3*f<n)
    (budget : count (fun p => !good p)≤f) (hs : s≤f) (p : Fin n) :
    tagCost (repeatedOrigins good) f (2*(f+1)) s p =
      if good p then 0 else count good*(n-1) := by
  let w := repeatedOrigins good
  let e := instanceFor w (s,fired w f s) p
  cases gp : good p with
  | true =>
    have silent := silent_if_unanimous_zero w f size budget (fun _ _ => rfl) s hs p gp
    simp only [tagCost,wire_inits_eq,wire_echoes_eq,physical_echo_cost_eq]
    change initCost e _ + echoCost e f _ = 0
    rw [init_cost_silent e _ silent]
    have no : wireEchoes e f (2*(f+1)-(2*s+1)) = 0 := silent_wire_echoes w f s _ p budget gp silent
    simpa only [Nat.zero_add,wire_echoes_eq,physical_echo_cost_eq] using no
  | false =>
    simp only [tagCost,wire_inits_eq,wire_echoes_eq,physical_echo_cost_eq]
    change initCost e _ + echoCost e f _ = count good * (n-1)
    have init : initCost e (2*(f+1))=0 := by simp [initCost,e,w,instanceFor,repeatedOrigins,gp]
    rw [init,Nat.zero_add]
    unfold echoCost
    congr 1
    apply congrArg count
    funext q
    cases gq : good q with
    | false => simp [e,w,instanceFor,repeatedOrigins,gq]
    | true =>
      have he := repeated_echo good f s p gp q gq (2*(f+1)-(2*s+1)) (by omega)
      change (good q && (run e f _).echoed q) = true
      simp [gq,he,e,w]

/-- This formula counts separate physical copies for distinct tags. It makes
    no restriction on how many different stages a faulty origin may initiate. -/
theorem repeated_traffic (good : Fin n → Bool) (f : Nat) (size : 3*f<n)
    (budget : count (fun p => !good p)≤f) :
    traffic (repeatedOrigins good) f (2*(f+1)) =
      (f+1) * (count (fun p => !good p) * (count good * (n-1))) := by
  let B := count good*(n-1)
  have row (s : Nat) (hs : s≤f) (ids : List (Fin n)) :
      (ids.map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum =
      ids.countP (fun p => !good p) * B := by
    induction ids with
    | nil => simp
    | cons p ids ih =>
      simp only [List.map_cons,List.sum_cons,ih,repeated_tag_cost good f s size budget hs p,List.countP_cons]
      cases gp : good p <;> simp [B,Nat.add_mul] <;> omega
  have cols (xs : List Nat) (valid : ∀ s ∈ xs, s≤f) :
      (xs.map (fun s => ((List.finRange n).map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum)).sum =
      xs.length * (count (fun p => !good p)*B) := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length, row s (valid s (by simp))]
      rw [ih (fun t m => valid t (by simp [m]))]
      exact Nat.add_comm _ _
  change ((List.range (f+1)).map (fun s => ((List.finRange n).map (tagCost (repeatedOrigins good) f (2*(f+1)) s)).sum)).sum = _
  simpa only [List.length_range] using
    cols (List.range (f+1)) (fun i m => Nat.le_of_lt_succ (List.mem_range.mp m))
private theorem bad_prefix_size (n m : Nat) (hm : m≤n) :
    count (fun p : Fin n => !(decide (m≤p.val))) = m := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m=0 := by omega
    rfl
  | succ n ih =>
    cases m with
    | zero => simp [count]
    | succ m =>
      have h := ih m (by omega)
      unfold count at h ⊢
      simpa [List.finRange_succ,List.countP_map,Function.comp_def] using h

/-- For separate physical copies per tag, no uniform cubic bound follows from
    n>3f alone. Both the population and the putative cubic coefficient can be
    prescribed lower bounds. All honest inputs in these executions are zero. -/
theorem no_uniform_cubic (C minimum : Nat) :
    ∃ (n f : Nat) (w : Network n), minimum ≤ n ∧ 3*f<n ∧
      count (fun p => !w.good p)=f ∧ (∀ p, w.input p=false) ∧
      C*n^3 < traffic w f (2*(f+1)) := by
  let f := 64*C+minimum+1
  let n := 3*f+1
  let good := fun p : Fin n => decide (f≤p.val)
  have hf : 0<f := by dsimp [f]; omega
  have size : 3*f<n := by simp [n]
  have m : count (fun p => !good p)=f := bad_prefix_size n f (by omega)
  have g : count good=n-f := by have := good_count_eq good; omega
  refine ⟨n,f,repeatedOrigins good,by dsimp [n,f]; omega,size,m,fun _ => rfl,?_⟩
  rw [repeated_traffic good f size (by omega),m,g]
  have small : n ≤ 4*f := by dsimp [n]; omega
  have enough : 64*C<f := by dsimp [f]; omega
  calc
    C*n^3 ≤ C*(4*f)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3)
    _ = (64*C)*f^3 := by simp [Nat.mul_pow,Nat.mul_comm,Nat.mul_assoc]
    _ < f*f^3 := Nat.mul_lt_mul_of_pos_right enough (Nat.pow_pos hf)
    _ = f * (f * (f*f)) := by simp [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (f+1)*(f*((n-f)*(n-1))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))

end DistributedAlgorithms.PolyByz
