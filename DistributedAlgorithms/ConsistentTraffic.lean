import DistributedAlgorithms.ConsistentBroadcast

namespace DistributedAlgorithms.ConsistentBroadcast
variable {n : Nat} {V : Type} [DecidableEq V]

/-- Each remote copy is counted at its receiving port. The local echo is already
    visible to the process but incurs no wire traffic. -/
def echoCopies (e : Execution n V) (f : Nat) (p : Fin n) : Nat → Nat
  | 0 => 0
  | k+1 => echoCopies e f p k + count (fun q =>
      e.good p && decide (q≠p) && echoPort e f k (run e f k) p q)

private theorem peer_count (p : Fin n) : count (fun q => decide (q≠p)) = n-1 := by
  have one := (List.nodup_finRange n).count_of_mem (List.mem_finRange p)
  rw [List.count_eq_countP] at one
  have parts := List.length_eq_countP_add_countP (fun q => q == p) (l := List.finRange n)
  simp only [List.length_finRange,one,beq_iff_eq] at parts
  unfold count
  exact Nat.eq_sub_of_add_eq (by simpa [Nat.add_comm] using parts.symm)

theorem echo_copies_eq (e : Execution n V) (f k : Nat) (p : Fin n) :
    echoCopies e f p k = (if e.good p then emissions e f p k else 0) * (n-1) := by
  induction k with
  | zero => simp [echoCopies,emissions]
  | succ k ih =>
    rw [echoCopies,ih,emissions]
    cases hp : e.good p with
    | false => simp [count]
    | true =>
      cases fire : emit e f k (run e f k) p <;>
        simp [echoPort,hp,fire,Nat.add_mul,count] <;>
        exact peer_count p

/-- Direct measurement over all honest ECHOs at all nonself ports in the prefix. -/
def wireEchoes (e : Execution n V) (f k : Nat) : Nat :=
  ((List.finRange n).map fun p => echoCopies e f p k).sum

theorem wire_echoes_eq (e : Execution n V) (f k : Nat) :
    wireEchoes e f k = physicalEchoCost e f k := by
  unfold wireEchoes physicalEchoCost
  generalize List.finRange n = xs
  induction xs with
  | nil => simp
  | cons p xs ih => simp only [List.map_cons,List.sum_cons]; rw [ih,echo_copies_eq,Nat.add_mul]

def wireInits (e : Execution n V) (time : Nat) : Nat :=
  count fun q => decide (e.tag.round ≤ time) && decide (q≠e.tag.origin) &&
    e.good e.tag.origin && gotInit e q

theorem wire_inits_eq (e : Execution n V) (t : Nat) : wireInits e t = initCost e t := by
  by_cases due : e.tag.round ≤ t <;> cases hg : e.good e.tag.origin <;> cases yes : e.initiated <;>
    simp [initCost,wireInits,due,hg,gotInit,yes,count] <;> exact peer_count _
end DistributedAlgorithms.ConsistentBroadcast
