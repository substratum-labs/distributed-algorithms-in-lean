import DistributedAlgorithms.IOA.AsyncBellmanFordFork
import DistributedAlgorithms.IOA.AsyncBellmanFordDiamondModel
import DistributedAlgorithms.IOA.AsyncBellmanFordDiamondValues

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

open IOA
open scoped NNReal

private def fork {depth : Nat} (i : Fin depth) : Fork (wiring depth) where
  direct := direct i
  enter := enter i
  exit := exit i
  from_enter := rfl
  from_exit := rfl
  to_exit := rfl
  front_relay := by intro impossible; cases impossible
  front_dest := by
    intro same
    have hit : (Sum.inl i.castSucc : Vertex depth) = .inl i.succ := same
    have val := congrArg Fin.val (Sum.inl.inj hit)
    simp at val
  relay_dest := by intro impossible; cases impossible
  distinct_branches := by intro impossible; cases impossible
  exit_forward := by intro impossible; cases impossible

private noncomputable def packets (depth layer : Nat) : List ℝ≥0 :=
  List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-layer)) (2^layer))

private theorem gap_values (stride gap n : Nat) (shorter : gap < stride) :
    (values stride n).Pairwise (fun a b => b+gap<a) := by
  have room (n : Nat) : ∀ m ∈ values stride n, m+gap < n*stride := by
    induction n with
    | zero => simp [values]
    | succ n ih =>
      intro m member
      rcases List.mem_cons.mp member with rfl | earlier
      · rw [Nat.succ_mul]
        omega
      · exact (ih _ earlier).trans_le (Nat.mul_le_mul_right stride (Nat.le_succ _))
  induction n with
  | zero => exact .nil
  | succ n ih => exact List.pairwise_cons.mpr ⟨room n,ih⟩

private theorem packets_gap {depth : Nat} (i : Fin depth) :
    (packets depth i.val).Pairwise (fun earlier later => later+(weights depth).cost (direct i) < earlier) := by
  have exponent : depth-i.val = depth-1-i.val+1 := by omega
  change (List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-i.val)) (2^i.val))).Pairwise _
  apply List.pairwise_map.mpr
  have h := gap_values (2^(depth-i.val)) (2^(depth-1-i.val)) (2^i.val) (by
    rw [exponent,pow_succ]
    have pos : 0 < 2^(depth-1-i.val) := by positivity
    omega)
  refine h.imp ?_
  intro x y less
  change (y : ℝ≥0)+(2^(depth-1-i.val) : Nat) < (x : ℝ≥0)
  exact_mod_cast less

private theorem packets_next {depth : Nat} (i : Fin depth) :
    (packets depth i.val).flatMap (fun m => [m+(weights depth).cost (direct i),m]) =
      packets depth (i.val+1) := by
  have exponent : depth-i.val = depth-1-i.val+1 := by omega
  have nextExponent : depth-(i.val+1) = depth-1-i.val := by omega
  change List.flatMap (fun (m : ℝ≥0) => [m+(weights depth).cost (direct i),m])
      (List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-i.val)) (2^i.val))) =
    List.map (fun n : Nat => (n : ℝ≥0)) (values (2^(depth-(i.val+1))) (2^(i.val+1)))
  rw [nextExponent,exponent,pow_succ',pow_succ' 2 i.val]
  have mapExpand := congrArg (List.map (fun n : Nat => (n : ℝ≥0)))
    (expand_values (2^(depth-1-i.val)) (2^i.val))
  rw [expand,List.map_flatMap] at mapExpand
  rw [List.flatMap_map]
  simpa only [weights,direct,List.map_cons,List.map_nil,Nat.cast_add,Function.comp_apply] using mapExpand

private def beginning (depth : Nat) : Config (Vertex depth) (Edge depth) :=
  fun c => match c with
  | .inl i => initial (wiring depth) (root depth) i
  | .inr _ => []

private theorem starts (depth : Nat) :
    (network (wiring depth) (root depth) (weights depth)).initial (beginning depth) := by
  intro c
  cases c <;> rfl

private def noStopActions {depth : Nat} (labels : List (Act (Vertex depth) (Edge depth))) : Prop :=
  ∀ i, .stop i ∉ labels

private structure Boundary (depth : Nat) (i : Fin (depth+1)) (s : Config (Vertex depth) (Edge depth)) : Prop where
  live : ∀ a, (node s a).stopped = false
  empty : ∀ d, inTransit s d = []
  advertised : ∀ d, d.2 = true → (wiring depth).source d = .inl i →
    (node s (.inl i)).pending d = packets depth i.val
  freshFront : ∀ j : Fin (depth+1), i.val < j.val →
    node s (.inl j) = initial (wiring depth) (root depth) (.inl j)
  freshRelay : ∀ j : Fin depth, i.val ≤ j.val →
    node s (.inr (.inl j)) = initial (wiring depth) (root depth) (.inr (.inl j))

private theorem nonroot_front {depth : Nat} (i : Fin (depth+1)) (pos : 0 < i.val) :
    (Sum.inl i : Vertex depth) ≠ root depth := by
  intro equal
  have h := congrArg Fin.val (Sum.inl.inj equal)
  simpa using h.symm.not_lt pos

private theorem next_boundary {depth : Nat} (i : Fin depth) {s : Config (Vertex depth) (Edge depth)}
    (previous : Boundary depth i.castSucc s) :
    ∃ t actions, Execution (network (wiring depth) (root depth) (weights depth)) s actions t ∧
      noStopActions actions ∧ Boundary depth i.succ t := by
  let f := fork i
  let A := network (wiring depth) (root depth) (weights depth)
  have relayFresh := previous.freshRelay i le_rfl
  have destFresh := previous.freshFront i.succ (Nat.lt_succ_self _)
  have relayUnknown : (node s f.relay).distance = none := by
    change (node s (.inr (.inl i))).distance = none
    rw [relayFresh]
    simp only [initial,root,reduceCtorEq,ite_false]
  have destNonroot := nonroot_front i.succ (Nat.zero_lt_succ _)
  have destUnknown : (node s f.dest).distance = none := by
    change (node s (.inl i.succ)).distance = none
    rw [destFresh]
    simp only [initial,destNonroot,ite_false]
  have setup : f.ready s (packets depth i.val) := by
    refine ⟨previous.live,previous.empty,previous.advertised _ rfl rfl,
      previous.advertised _ rfl rfl,?_⟩
    change (node s (.inr (.inl i))).pending (exit i) = []
    rw [relayFresh]
    simp only [initial,root,reduceCtorEq,false_and,ite_false]
  have enterZero : (weights depth).cost f.enter = 0 := rfl
  have exitZero : (weights depth).cost f.exit = 0 := rfl
  have pos : 0 < (weights depth).cost f.direct := by
    change 0 < ((2^(depth-1-i.val) : Nat) : ℝ≥0)
    exact_mod_cast (show 0 < (2 : Nat)^(depth-1-i.val) by positivity)
  obtain ⟨t,run,ready,out,other⟩ :=
    f.whole_layer (root := root depth) s (packets depth i.val) pos enterZero exitZero setup
      (packets_gap i) (fun _ _ => by rw [destUnknown]; trivial)
      (fun _ _ => by rw [relayUnknown]; trivial)
  refine ⟨t,_,run,?_,⟨ready.1,ready.2.1,?_,?_,?_⟩⟩
  · intro a member
    obtain ⟨m,_,one⟩ := List.mem_flatMap.mp member
    simp [Fork.actions] at one
  · intro d forward fromDest
    have outPort : f.outputs d := by
      refine ⟨fromDest,?_,?_⟩
      all_goals
        intro eq
        have hit := congrArg Prod.snd eq
        rw [forward] at hit
        contradiction
    have before : (node s (.inl i.succ)).pending d = [] := by
      rw [destFresh]
      simp only [initial,destNonroot,false_and,ite_false]
    calc
      _ = (node s f.dest).pending d ++ (packets depth i.val).flatMap
          (fun m => [m+(weights depth).cost f.direct,m]) := out d outPort
      _ = _ := by
        change (node s (.inl i.succ)).pending d ++ (packets depth i.val).flatMap
          (fun m => [m+(weights depth).cost (direct i),m]) = _
        rw [before,List.nil_append,packets_next i]
        rfl
  · intro j later
    change i.val+1 < j.val at later
    have diffFront : (Sum.inl j : Vertex depth) ≠ f.front := by
      intro eq
      have val := congrArg Fin.val (Sum.inl.inj eq)
      change j.val = i.val at val
      omega
    have diffDest : (Sum.inl j : Vertex depth) ≠ f.dest := by
      intro eq
      have val := congrArg Fin.val (Sum.inl.inj eq)
      change j.val = i.val+1 at val
      omega
    exact (other _ diffFront (by intro eq; cases eq) diffDest).trans (previous.freshFront j (show i.val < j.val by omega))
  · intro j later
    change i.val+1 ≤ j.val at later
    have diffRelay : (Sum.inr (.inl j) : Vertex depth) ≠ f.relay := by
      intro eq
      have same := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj eq))
      omega
    exact (other _ (by intro eq; cases eq) diffRelay (by intro eq; cases eq)).trans
      (previous.freshRelay j (show i.val ≤ j.val by omega))

private theorem walk_layers (depth : Nat) :
    ∀ i (within : i ≤ depth), ∃ s actions,
      Execution (network (wiring depth) (root depth) (weights depth)) (beginning depth) actions s ∧
      noStopActions actions ∧ Boundary depth ⟨i,by omega⟩ s := by
  intro i
  induction i with
  | zero =>
    intro within
    refine ⟨beginning depth,[],.nil _,by intro; simp,⟨fun _ => rfl,fun _ => rfl,?_,fun _ _ => rfl,fun _ _ => rfl⟩⟩
    intro d _ forward
    change (initial (wiring depth) (root depth) (.inl ⟨0,by omega⟩)).pending d = _
    rw [show (packets depth 0) = [0] by simp [packets,values]]
    simp [initial,root,forward]
  | succ i ih =>
    intro within
    obtain ⟨s,before,run,quiet,ready⟩ := ih (by omega)
    let k : Fin depth := ⟨i,by omega⟩
    obtain ⟨t,actions,advance,advanceQuiet,done⟩ := next_boundary (i := k) ready
    exact ⟨t,before++actions,concatenate run advance,fun v hit => (List.mem_append.mp hit).elim (quiet v) (advanceQuiet v),done⟩

def isSend {depth : Nat} : Act (Vertex depth) (Edge depth) → Bool
  | .send _ _ => true
  | _ => false

/-- A legal stop-free initialized execution of the actual network places
exponentially many advertisements on the final physical FIFO. -/
theorem exponential_fifo_prefix (depth : Nat) :
    ∃ s t actions,
      (network (wiring depth) (root depth) (weights depth)).initial s ∧
      Execution (network (wiring depth) (root depth) (weights depth)) s actions t ∧
      (∀ i, .stop i ∉ actions) ∧
      (inTransit t (finalPort depth)).length = 2^depth ∧
      2^depth ≤ (actions.filter isSend).length := by
  obtain ⟨s,prior,run,quiet,ready⟩ := walk_layers depth depth le_rfl
  have enqueued := ready.advertised (finalPort depth) rfl (final_port_ends depth).1
  let values := packets depth depth
  obtain ⟨t,send,channel⟩ := send_pending_list (root := root depth) (w := weights depth)
    s (finalPort depth) values (ready.live _) enqueued
  refine ⟨beginning depth,t,_,starts depth,concatenate run send,?_,?_,?_⟩
  · intro i hit
    rcases List.mem_append.mp hit with before | after
    · exact quiet i before
    · obtain ⟨_,_,conflict⟩ := List.mem_map.mp after
      cases conflict
  · rw [channel,ready.empty,List.nil_append]
    simp [values,packets,values_length]

  · have sentCount : ((values.map fun m => (.send (finalPort depth) m : Act (Vertex depth) (Edge depth))).filter isSend).length =
        2^depth := by
      have all : (values.map fun m => (.send (finalPort depth) m : Act (Vertex depth) (Edge depth))).all isSend = true := by simp [isSend]
      rw [List.filter_eq_self.mpr (List.all_eq_true.mp all),List.length_map]
      simp [values,packets,values_length]
    rw [List.filter_append,List.length_append,sentCount]
    exact Nat.le_add_left _ _

end DistributedAlgorithms.AsyncBellmanFord.Diamond
