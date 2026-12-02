import DistributedAlgorithms.MutualExclusion.Enabledness

/-! Negative control for the change of environment in Lemma 10.1. -/
namespace DistributedAlgorithms.MutualExclusion

open IOA SharedMemory.LocalReplay

/-- This user requests once and keeps any resource it receives. -/
@[reducible] def retaining {n} (M : Signature n) : Collection M where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨_,rfl⟩
  remainder h := h
  send b u v := b = .tryEntry ∧ u = .remainder ∧ v = .trying
  receive b _ v := v = b.target
  internal _ _ _ := False
  receptive _ _ := ⟨_,rfl⟩
  sends := by rintro _ _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  receives h := h
  silent := False.elim

/-- For *any* one-process solution, an admissible user can reach a fair
terminal critical state. Even the idle suffix of this execution never drains. -/
theorem fair_terminal_holder {M : Signature 1} {A : Machine M} (sol : Solves A) :
    ∃ (r : Path (Config (retaining M)) (Label M)) (xs : List (Label M × Config (retaining M))),
      r.IsFairExecution (tasks A (retaining M)) ∧ r.events = Word.ofList xs ∧
      At r xs.length 0 = .critical := by
  let U := retaining M
  obtain ⟨machine,init⟩ := (system A).initialized
  let z : Config U := (machine,fun _ => .remainder)
  obtain ⟨q,hq⟩ := A.procInput (i := 0) Request.tryEntry (machine.proc 0)
  let t : Config U := (⟨Function.update machine.proc 0 q,machine.heap⟩,fun _ => .trying)
  let a : Label M := ⟨0,.port .input .tryEntry⟩
  have st : (closed A U).step z a t :=
    ⟨⟨⟨by simpa [z,t,a] using hq,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
      ⟨rfl,rfl,rfl⟩,fun j ne => False.elim (ne (Subsingleton.elim j 0))⟩
  let p := Path.ofList z [(a,t)]
  have run : p.IsExecution (closed A U) := by
    refine ⟨⟨init,fun _ => rfl⟩,?_⟩
    intro k b u he
    cases k with
    | zero => cases Option.some.inj he; exact st
    | succ k => simp [p,Path.ofList,Word.ofList] at he
  obtain ⟨_,r,join,_⟩ := fair_execution_extension (tasks A U) run (xs := [(a,t)]) rfl
  have boundary : r.stateAt 1 = t := join.boundary.trans join.suffix_start
  have trying j : At r 1 j = .trying := congrArg (fun v => regionAt U v j) boundary
  obtain ⟨k,_,i,v,he⟩ := sol.entryProgress U _ (tasks_process ..) r join.execution 1
    ⟨0,trying 0⟩ (fun j h => Region.noConfusion ((trying j).symm.trans h))
  have holds : regionAt U v i = .critical := (join.execution.1.2 k _ v he).2.1
  have reach := reachable_at join.execution.1 (k+1)
  rw [Path.stateAt,he] at reach
  have all j : regionAt U v j = .critical := Subsingleton.elim j i ▸ holds
  obtain ⟨s,as,start,seg⟩ := reach
  obtain ⟨xs,_,legal,last⟩ := seg.exists_path
  let stop := Path.ofList s xs
  have terminal : ∀ c, ¬ (tasks A U).Enabled c v := by
    rintro ⟨j,flag⟩ ⟨⟨o,op⟩,u,mem,step⟩
    obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
    cases flag with
    | true =>
      apply sol.quiescent U v ⟨s,as,start,seg⟩ o _ ⟨_,_,⟨rfl,kind⟩,step⟩
      rw [all]
      simp [Active]
    | false =>
      have usr := step.2.1
      cases op with
      | port d b => cases d with
        | input => exact Region.noConfusion ((all o).symm.trans usr.2.1)
        | output => cases kind
      | user _ => exact usr
      | _ => cases kind
  refine ⟨stop,xs,⟨⟨start,legal⟩,(stop.fair_iff_of_finite _ (xs := xs) rfl).2 ?_⟩,rfl,?_⟩
  · exact last ▸ terminal
  · exact (congrArg (fun v => regionAt U v 0) last).trans (all 0)

end DistributedAlgorithms.MutualExclusion
