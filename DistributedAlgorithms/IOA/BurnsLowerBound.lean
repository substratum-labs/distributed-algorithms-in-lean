import DistributedAlgorithms.IOA.BurnsThreeLineJoin
import Mathlib.Data.Nat.Log

namespace DistributedAlgorithms.Burns

open IOA
open DistributedAlgorithms.Ring

variable {State Message Private : Type}
variable {P : Protocol State Message Private}

/-- The singleton liveness and two-node safety consequences already
force one of every two identifiers to initiate a send. -/
theorem one_of_two_ids_initiates (elects : SolvesRingElection P) {a b : Nat} (different : a ≠ b) :
    LineCost P (singletonID a) 1 ∨ LineCost P (singletonID b) 1 := by
  apply one_or_other_initiates _ _ different
  · intro id
    have distinct : Function.Injective (singletonID id) := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨tasks,live,_⟩ := elects _ distinct
    obtain ⟨r,fair,stopFree⟩ := exists_stop_free_fair (singletonID id) tasks
    obtain ⟨i,k,t,announced⟩ := live r fair stopFree
    rw [Fin.eq_zero i] at announced
    exact ⟨r,fair.1,stopFree,k,t,announced⟩
  · intro uid unique s t a initial legal stopFree i j outI outJ
    obtain ⟨tasks,_,safe⟩ := elects _ unique
    obtain ⟨r,fair,stillFree,retained⟩ := extend_stop_free_fair uid tasks initial legal stopFree
    obtain ⟨k,u,first⟩ := retained _ outI
    obtain ⟨l,v,second⟩ := retained _ outJ
    exact safe r fair stillFree i j k l u v first second

theorem infinite_initiating_ids (elects : SolvesRingElection P) :
    ∃ ids : Nat → Nat, Function.Injective ids ∧ ∀ j, LineCost P (singletonID (ids j)) 1 := by
  classical
  by_cases bad : ∃ id, ¬ LineCost P (singletonID id) 1
  · obtain ⟨id,failed⟩ := bad
    refine ⟨fun j => id+1+j,fun i j eq => by change id+1+i = id+1+j at eq; omega,?_⟩
    intro j
    exact (one_of_two_ids_initiates elects (a := id) (b := id+1+j) (by omega)).resolve_left failed
  · exact ⟨id,Function.injective_id,fun j => by by_contra h; exact bad ⟨j,h⟩⟩

structure CostFamily (P : Protocol State Message Private) (w cost : Nat) [NeZero w] where
  ids : Nat → Fin w → Nat
  distinct : Function.Injective (fun x : Nat × Fin w => ids x.1 x.2)
  realizes : ∀ j, LineCost P (ids j) cost

/-- Form a disjoint two-process seed line from every two successive
members of an infinite family of initiating identifiers. -/
theorem seed_family (elects : SolvesRingElection P) : Nonempty (CostFamily P 2 1) := by
  obtain ⟨ids,distinct,starts⟩ := infinite_initiating_ids elects
  let uid := fun j (i : Fin 2) => ids (2*j+i.val)
  refine ⟨⟨uid,?_,?_⟩⟩
  · rintro ⟨j,i⟩ ⟨k,l⟩ eq
    have same : 2*j+i.val = 2*k+l.val := distinct eq
    have boundI := i.isLt
    have boundL := l.isLt
    exact Prod.ext (by dsimp; omega) (Fin.ext (by dsimp; omega))
  · intro j
    obtain ⟨s,t,a,initial,run,allowed,count⟩ := join_line_costs (starts (2*j)) (starts (2*j+1))
    have idsEq : joinedIDs (singletonID (ids (2*j))) (singletonID (ids (2*j+1))) = uid j := by
      funext p
      have bound := p.isLt
      have choices : p = 0 ∨ p = 1 := by
        by_cases zero : p.val = 0
        · exact Or.inl (Fin.ext zero)
        · exact Or.inr (Fin.ext (by change p.val = 1; omega))
      rcases choices with rfl | rfl
      · change ids (2*j) = ids (2*j+0)
        rw [Nat.add_zero]
      · rfl
    rw [idsEq] at initial run
    exact ⟨s,t,a,initial,run,allowed,(by decide : 1 ≤ 1+1).trans count⟩

private theorem paired_ids_at {w : Nat} (a b : Fin w → Nat) (slot : Fin 2) (i : Fin w) :
    pairedIDs a b (place slot i) =
      (Fin.cases (motive := fun _ => Fin w → Nat) a (fun _ => b) slot) i := by
  simp [pairedIDs,place]

/-- Double the width by choosing one ordered join from each disjoint
triple. Injectivity of the original IDs survives all choices. -/
theorem double_family {h cost : Nat} [NeZero (2*h)] [NeZero (2*h*2)] [NeZero (2*h*3)]
    (elects : SolvesRingElection P) (old : CostFamily P (2*h) cost) :
    Nonempty (CostFamily P (2*h*2) (2*cost+h)) := by
  classical
  let triple (j : Nat) (q : Fin 3) := old.ids (3*j+q.val)
  have joins (j : Nat) : ∃ a b : Fin 3, a ≠ b ∧
      LineCost P (pairedIDs (triple j a) (triple j b)) (2*cost+h) := by
    apply three_line_join elects (triple j)
    · rintro ⟨a,i⟩ ⟨b,l⟩ eq
      have same : (3*j+a.val,i) = (3*j+b.val,l) := old.distinct eq
      have indexes : 3*j+a.val = 3*j+b.val := congrArg (fun x : Nat × Fin (2*h) => x.1) same
      have pos : i = l := congrArg (fun x : Nat × Fin (2*h) => x.2) same
      have valueEq : a.val = b.val := by omega
      exact Prod.ext (Fin.ext valueEq) pos
    · intro q
      exact old.realizes _
  choose first second separated enough using joins
  let choice (j : Nat) : Fin 2 → Fin 3 := Fin.cases (first j) (fun _ => second j)
  have choiceInj (j : Nat) : Function.Injective (choice j) := by
    have alternatives (p : Fin 2) : p = 0 ∨ p = 1 := by
      have bound := p.isLt
      by_cases zero : p.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by omega))
    intro a b eq
    rcases alternatives a with rfl | rfl <;> rcases alternatives b with rfl | rfl
    · rfl
    · exact (separated j eq).elim
    · exact (separated j eq.symm).elim
    · rfl
  let uid j := pairedIDs (triple j (first j)) (triple j (second j))
  have bySlot (j : Nat) (s : Fin 2) (i : Fin (2*h)) :
      uid j (place s i) = old.ids (3*j+(choice j s).val) i := by
    change pairedIDs (triple j (first j)) (triple j (second j)) (place s i) = _
    rw [paired_ids_at]
    refine Fin.cases ?_ ?_ s
    · rfl
    · intro t
      rfl
  refine ⟨⟨uid,?_,enough⟩⟩
  rintro ⟨j,p⟩ ⟨k,q⟩ eq
  obtain ⟨⟨s,i⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective p
  obtain ⟨⟨t,l⟩,rfl⟩ := (blockCoordinates (2*h) 2).surjective q
  change uid j (place s i) = uid k (place t l) at eq
  rw [bySlot,bySlot] at eq
  have same : (3*j+(choice j s).val,i) = (3*k+(choice k t).val,l) := old.distinct eq
  have indexes := congrArg (fun x : Nat × Fin (2*h) => x.1) same
  have pos := congrArg (fun x : Nat × Fin (2*h) => x.2) same
  dsimp at indexes pos
  have low := (choice j s).isLt
  have high := (choice k t).isLt
  have sameLine : j = k := by omega
  subst k
  have sameSlot : s = t := choiceInj j (Fin.ext (by omega))
  subst t
  subst l
  rfl

def dyadicCost : Nat → Nat
  | 0 => 1
  | k+1 => 2*dyadicCost k + 2^k

private theorem cost_closed_form (k : Nat) :
    4*dyadicCost k = (2*2^k)*(k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have algebra (x y : Nat) : 2*(x*y)+2*x = (x*2)*(y+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      ac_rfl
    calc
      4*dyadicCost (k+1) = 2*(4*dyadicCost k)+2*(2*2^k) := by
        rw [dyadicCost]
        omega
      _ = 2*((2*2^k)*(k+2))+2*(2*2^k) := by rw [ih]
      _ = ((2*2^k)*2)*((k+2)+1) := algebra _ _
      _ = (2*2^(k+1))*(k+1+2) := by
        have factorEq : (2*2^k)*2 = 2*2^(k+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
        rw [factorEq,show k+2+1 = k+1+2 by omega]

private instance positiveWidth (r : Nat) : NeZero (2*2^r) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))⟩

/-- One infinite disjoint family exists at each dyadic width. The
witnessed costs refer to the real open-line execution semantics. -/
theorem dyadic_family (elects : SolvesRingElection P) (r : Nat) :
    Nonempty (CostFamily P (2*2^r) (dyadicCost r)) := by
  induction r with
  | zero => exact seed_family elects
  | succ r ih =>
    obtain ⟨old⟩ := ih
    let _ : NeZero (2*2^r*2) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (by decide))⟩
    let _ : NeZero (2*2^r*3) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (by decide))⟩
    have next := double_family elects old
    simpa only [dyadicCost,Nat.pow_succ,← Nat.mul_assoc] using next

theorem dyadic_line_lower_bound (elects : SolvesRingElection P) (r : Nat) :
    ∃ uid : Fin (2*2^r) → Nat, Function.Injective uid ∧
      LineCost P uid (dyadicCost r) ∧ 4*dyadicCost r = (2*2^r)*(r+2) := by
  obtain ⟨family⟩ := dyadic_family elects r
  exact ⟨family.ids 0,fun i j eq =>
    congrArg (fun x : Nat × Fin (2*2^r) => x.2) (family.distinct (a₁ := (0,i)) (a₂ := (0,j)) eq),
    family.realizes 0,cost_closed_form r⟩

private def extendedIDs {m n : Nat} (original : Fin m → Nat) (i : Fin n) : Nat :=
  if p : i.val < m then original ⟨i.val,p⟩ else (Finset.univ.sup original)+1+i.val

private theorem extended_ids_injective {m n : Nat} {original : Fin m → Nat}
    (unique : Function.Injective original) : Function.Injective (extendedIDs (n := n) original) := by
  intro i j eq
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · have same : original ⟨i.val,hi⟩ = original ⟨j.val,hj⟩ := by
      simpa [extendedIDs,hi,hj] using eq
    exact Fin.ext (congrArg (fun p : Fin m => p.val) (unique same))
  · have bounded : original ⟨i.val,hi⟩ ≤ Finset.univ.sup original := Finset.le_sup (Finset.mem_univ _)
    simp [extendedIDs,hi,hj] at eq
    omega
  · have bounded : original ⟨j.val,hj⟩ ≤ Finset.univ.sup original := Finset.le_sup (Finset.mem_univ _)
    simp [extendedIDs,hi,hj] at eq
    omega
  · simp [extendedIDs,hi,hj] at eq
    exact Fin.ext eq

/-- Embed a witnessed open line into a larger initialized distinct-ID
ring. All its actual sends remain in the prefix with their original
multiplicity. New vertices can be idle throughout this finite prefix. -/
theorem pad_open_line {m n cost : Nat} [NeZero m] [NeZero n] (fits : m ≤ n)
    {uid : Fin m → Nat} (unique : Function.Injective uid) (line : LineCost P uid cost) :
    ∃ (ids : Fin n → Nat) (s t : Config (Fin n) State Message)
        (a : List (Act (Fin n) Message Private)),
      Function.Injective ids ∧ (network P ringTarget ids).initial s ∧
      Execution (network P ringTarget ids) s a t ∧ NoStopsIn a ∧ cost ≤ sends a := by
  obtain ⟨s,t,a,initial,run,quiet,count⟩ := line
  let f : Fin m → Fin n := Fin.castLE fits
  let ids := extendedIDs (n := n) uid
  have inImage : ∀ i, ids (f i) = uid i := by
    intro i
    simp [ids,f,extendedIDs,i.isLt]
  have injection : Function.Injective f := Fin.castLE_injective _
  have asCyclic : f = cyclicEmbedding (0 : Fin n) := by
    funext i
    apply Fin.ext
    have small := i.isLt.trans_le fits
    have pos := Nat.pos_of_ne_zero (NeZero.ne n)
    change i.val = ((0 % n)+i.val) % n
    simp [Nat.mod_eq_of_lt small]
  have targets (e : Edge (Fin m)) (inside : insideLine e) :
      ringTarget (mapEdge f e) = f (ringTarget e) := by
    rw [asCyclic]
    exact cyclic_embedding_preserves_target _ _ inside
  obtain ⟨base,baseInit⟩ := (network P ringTarget ids).initialized
  refine ⟨ids,_,_,a.map (mapAction f),extended_ids_injective unique,
    overlay_initial injection inImage initial baseInit,
    replay_execution (ids' := ids) injection targets run quiet base,?_,?_⟩
  · intro i member
    obtain ⟨event,hit,eq⟩ := List.mem_map.mp member
    have allowed := quiet event hit
    cases event <;> cases eq
    exact allowed
  · simpa only [sends_map] using count

/-- Burns's worst-case asynchronous ring-election send lower bound,
with an explicit constant and a genuine finite execution witness at
every population size at least two. -/
theorem burns_send_lower_bound (elects : SolvesRingElection P) (n : Nat) [NeZero n]
    (atLeastTwo : 2 ≤ n) :
    ∃ (ids : Fin n → Nat) (s t : Config (Fin n) State Message)
        (a : List (Act (Fin n) Message Private)),
      Function.Injective ids ∧ (network P ringTarget ids).initial s ∧
      Execution (network P ringTarget ids) s a t ∧ NoStopsIn a ∧
      n*(Nat.log 2 n+1) ≤ 8*sends a := by
  let d := Nat.log 2 n
  let r := d-1
  let m := 2*2^r
  have positiveD : 0 < d := Nat.log_pos (by decide) atLeastTwo
  have dEq : r+1 = d := by dsimp [r]; omega
  have widthEq : m = 2^d := by
    change 2*2^r = 2^d
    rw [← dEq,Nat.pow_succ,Nat.mul_comm (2^r)]
  have fits : m ≤ n := widthEq ▸ Nat.pow_log_le_self 2 (NeZero.ne n)
  have double : n < 2*m := by
    have estimate := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    change n < 2^(d+1) at estimate
    rw [widthEq]
    rwa [Nat.pow_succ,Nat.mul_comm (2^d) 2] at estimate
  obtain ⟨old,uidDistinct,line,costIdentity⟩ := dyadic_line_lower_bound elects r
  obtain ⟨ids,s,t,a,unique,initial,run,stopFree,count⟩ := pad_open_line fits uidDistinct line
  refine ⟨ids,s,t,a,unique,initial,run,stopFree,?_⟩
  change n*(d+1) ≤ 8*sends a
  have costExact : 4*dyadicCost r = m*(d+1) := by
    change 4*dyadicCost r = (2*2^r)*(d+1)
    rw [costIdentity,← dEq]
  calc
    n*(d+1) ≤ (2*m)*(d+1) := Nat.mul_le_mul_right _ double.le
    _ = 2*(m*(d+1)) := Nat.mul_assoc _ _ _
    _ = 2*(4*dyadicCost r) := by rw [costExact]
    _ ≤ 8*sends a := by omega

private theorem count_prepended {S T : Type} (xs : List S) (tail : Word S) (f : S → Option T) :
    (Word.prepend xs tail).count f xs.length = xs.countP (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Word.cons x (Word.prepend xs tail)).count f (xs.length+1) = _
    rw [Word.count_cons,ih,List.countP_cons]

/-- For every size at least two, a fair stop-free ring with distinct IDs
has a finite event cutoff witnessing the lower bound on sends. The fair
extension retains indices and repeated messages of the actual prefix. -/
theorem burns_fair_send_lower_bound (elects : SolvesRingElection P) (n : Nat) [NeZero n]
    (atLeastTwo : 2 ≤ n) :
    ∃ (uids : Fin n → Nat), Function.Injective uids ∧
      ∃ (tasks : TaskPartition (network P ringTarget uids))
        (r : Path (Config (Fin n) State Message) (Act (Fin n) Message Private)) (cut : Nat),
        r.IsFairExecution tasks ∧ StopFree r ∧
        n*(Nat.log 2 n+1) ≤ 8*PointToPoint.sendCount r cut := by
  obtain ⟨uids,s,t,a,unique,initial,run,quiet,paid⟩ := burns_send_lower_bound elects n atLeastTwo
  obtain ⟨tasks,_,_⟩ := elects uids unique
  obtain ⟨xs,suffix,r,labels,join,stopFree⟩ := fair_join_stop_free uids tasks initial run quiet
  have preserved : PointToPoint.sendCount r xs.length = sends a := by
    rw [join.path_eq,← labels]
    simp only [PointToPoint.sendCount,Path.join,count_prepended,sends,List.countP_map]
    congr 1
    funext e
    obtain ⟨action,state⟩ := e
    cases action <;> rfl
  refine ⟨uids,unique,tasks,r,xs.length,join.execution,stopFree,?_⟩
  rwa [preserved]

end DistributedAlgorithms.Burns
