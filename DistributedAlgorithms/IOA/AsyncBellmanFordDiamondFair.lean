import DistributedAlgorithms.IOA.AsyncBellmanFordDiamondSchedule
import DistributedAlgorithms.IOA.AsyncBellmanFordDelivery
import DistributedAlgorithms.IOA.FairExtension

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

open IOA
open scoped NNReal

private theorem stop_input (depth : Nat) (i : Vertex depth) :
    inputRole (network (wiring depth) (root depth) (weights depth)) (.stop i) = true := by
  classical
  let P := endpoints (wiring depth) (root depth) (weights depth)
  have role (c : PointToPoint.Component (Vertex depth) (Edge depth)) :
      (PointToPoint.family P c).role (.stop i) = if c = .inl i then .input else .absent := by
    rw [PointToPoint.family_role]
    simp [PointToPoint.role,PointToPoint.control,PointToPoint.listener,eq_comm]
  have out : ¬ ∃ c, (PointToPoint.family P c).role (.stop i) = .output := by
    rintro ⟨c,eq⟩
    rw [role] at eq
    split at eq <;> cases eq
  have internal : ¬ ∃ c, (PointToPoint.family P c).role (.stop i) = .internal := by
    rintro ⟨c,eq⟩
    rw [role] at eq
    split at eq <;> cases eq
  have inp : ∃ c, (PointToPoint.family P c).role (.stop i) = .input := ⟨.inl i,by simp [role]⟩
  change decide (familyRole (PointToPoint.family P) (.stop i) = .input) = true
  simp [familyRole,out,internal,inp]

private theorem no_input_no_stop (depth : Nat) {r : Path (Config (Vertex depth) (Edge depth)) (Act (Vertex depth) (Edge depth))}
    (empty : r.inputs (network (wiring depth) (root depth) (weights depth)) = Word.ofList []) :
    NoStops r := by
  let A := network (wiring depth) (root depth) (weights depth)
  intro k i t stop
  let label := fun e : Act (Vertex depth) (Edge depth) × Config (Vertex depth) (Edge depth) => some e.1
  let j := r.events.count label k
  have action : r.actions.get? j = some (.stop i) :=
    Word.filterMap_at_count r.events label (n := k) (by simp [stop,label])
  let keep := Option.guard (inputRole A)
  have kept : (r.actions.get? j).bind keep = some (.stop i) :=
    by simp [action,keep,Option.guard,A,stop_input]
  have hit := Word.filterMap_at_count r.actions keep kept
  change (r.inputs A).get? _ = _ at hit
  rw [empty] at hit
  simp [Word.ofList] at hit

private theorem count_prepended {S T : Type} (xs : List S) (tail : Word S) (f : S → Option T) :
    (Word.prepend xs tail).count f xs.length = xs.countP (fun x => (f x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Word.cons x (Word.prepend xs tail)).count f (xs.length+1) = _
    rw [Word.count_cons,ih,List.countP_cons]

/-- The finite witness extends with no additional inputs. The final directed
link has already sent at least two to the power of the number of diamonds. -/
theorem exponential_sends_in_fair_execution (depth : Nat) :
    ∃ (r : Path (Config (Vertex depth) (Edge depth)) (Act (Vertex depth) (Edge depth))), ∃ k,
      r.IsFairExecution (tasks (wiring depth) (root depth) (weights depth)) ∧ NoStops r ∧
      2^depth ≤ (PointToPoint.linkSent r (finalPort depth) k).length ∧
      2^depth ≤ PointToPoint.sendCount r k := by
  obtain ⟨s,t,actions,init,run,quiet,full,sendCount⟩ := exponential_fifo_prefix depth
  obtain ⟨xs,labels,legal,last⟩ := run.exists_path
  obtain ⟨suffix,r,join,noInputs⟩ := fair_execution_extension
    (tasks (wiring depth) (root depth) (weights depth)) (r := Path.ofList s xs) ⟨init,legal⟩ rfl
  have suffixNoStops := no_input_no_stop depth noInputs
  have runNoStops : NoStops r := by
    intro j i u hit
    rw [join.path_eq] at hit
    change (Word.prepend xs suffix.events).get? j = some (.stop i,u) at hit
    by_cases before : j < xs.length
    · rw [Word.prepend_get?_lt _ _ before] at hit
      exact quiet i (labels ▸ List.mem_map.mpr
        ⟨(.stop i,u),List.mem_iff_getElem?.mpr ⟨j,hit⟩,rfl⟩)
    · rw [show j = xs.length+(j-xs.length) by omega,Word.prepend_get?_add] at hit
      exact suffixNoStops _ i u hit
  have boundary : r.stateAt xs.length = t := join.boundary.trans (join.suffix_start.trans last)
  have balance := PointToPoint.link_queue_balance (endpoints (wiring depth) (root depth) (weights depth))
      r (finalPort depth) join.execution.1 xs.length
  rw [boundary] at balance
  have length := congrArg List.length balance
  rw [List.length_append] at length
  change _ + (inTransit t (finalPort depth)).length = _ at length
  rw [full] at length
  have preserved : PointToPoint.sendCount r xs.length = (actions.filter isSend).length := by
    rw [join.path_eq,← labels]
    simp only [PointToPoint.sendCount,Path.join,count_prepended,← List.countP_eq_length_filter,List.countP_map]
    congr 1
    funext pair
    obtain ⟨a,_⟩ := pair
    cases a <;> rfl
  exact ⟨r,xs.length,join.execution,runNoStops,by omega,preserved.symm ▸ sendCount⟩

end DistributedAlgorithms.AsyncBellmanFord.Diamond
