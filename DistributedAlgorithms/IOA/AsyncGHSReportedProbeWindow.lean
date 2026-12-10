import DistributedAlgorithms.IOA.AsyncGHSReciprocalDonorCrossing

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem empty_slot_after_nonsearching_service
    (run : r.IsExecution (network G)) {j i t}
    (event : r.events.get? j = some (.internal i (),t))
    (empty : (r.stateAt j (.inl i)).testing = none)
    (counts : ProbeMessageInvariant G (r.stateAt j))
    (noSearch : ∀ p l f tail, (r.stateAt j (.inl i)).inbox =
      (p,.initiate l f .searching) :: tail → False) :
    (t (.inl i)).testing = none := by
  have participant : Participates (process G i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have localStep : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using participant
  obtain ⟨⟨p,packet⟩,tail,head⟩ := List.exists_cons_of_ne_nil localStep.2.2.2.1
  rw [service_head_effect run.2 event head]
  let s := {r.stateAt j (.inl i) with inbox := tail}
  have slot : s.testing = none := empty
  have awakeSlot : (wake (G.incident i) G.weight s).testing = none := by
    unfold wake
    split
    · split <;> exact slot
    · exact slot
  have relay (x : State Port) : (relayReport x).testing = x.testing := by
    unfold relayReport
    split
    · split <;> rfl
    · rfl
  have best (x : State Port) (value : Option Nat) :
      (updateBest x p value).testing = x.testing := by
    unfold updateBest
    split <;> rfl
  have follow : (followBest s).testing = none := by
    unfold followBest
    split
    · exact slot
    · split <;> exact slot
  change (dispatch (G.incident i) G.weight s p packet).testing = none
  cases packet with
  | connect l =>
    unfold dispatch receiveConnect
    dsimp only
    split
    · split
      · exact awakeSlot
      · split <;> exact awakeSlot
    · split <;> exact awakeSlot
  | initiate l f mode =>
    cases mode with
    | searching => exact (noSearch p l f tail head).elim
    | settled => exact slot
  | test l f =>
    unfold dispatch receiveTest
    dsimp only
    split
    · exact awakeSlot
    · split
      · exact awakeSlot
      · have different : (none : Option Port) ≠ some p := fun equal => by cases equal
        rw [awakeSlot, ite_eq_right different]
        unfold rejectBasic
        split <;> exact awakeSlot
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (G.weight p)))).testing = none
    rw [relay,best]
  | reject =>
    have live := (buffered_test_reply_matches G run j (head ▸ List.mem_cons_self ..) rfl counts).2
    have impossible := empty.symm.trans live
    cases impossible
  | report v =>
    change (receiveReport s p v).testing = none
    unfold receiveReport
    split
    · rw [relay,best]
      exact slot
    · split
      · exact slot
      · split
        · exact follow
        · split <;> exact slot
  | changeRoot => exact follow

/-- With correct probe accounting, an empty probe slot cannot reopen
before an actual searching Initiate installation. Ordinary settled
installations are allowed throughout the interval. -/
theorem probe_slot_stays_empty_until_searching_installation
    (run : r.IsExecution (network G)) {a b i}
    (ordered : a ≤ b) (empty : (r.stateAt a (.inl i)).testing = none)
    (counts : ∀ j, a ≤ j → j < b → ProbeMessageInvariant G (r.stateAt j))
    (noSearch : ∀ j, a ≤ j → j < b → ∀ t p l f tail,
      r.events.get? j = some (.internal i (),t) →
      (r.stateAt j (.inl i)).inbox = (p,.initiate l f .searching) :: tail → False) :
    (r.stateAt b (.inl i)).testing = none := by
  induction ordered with
  | refl => exact empty
  | @step j aj ih =>
    have jBefore := Nat.lt_succ_self j
    have old := ih (fun h ah hj => counts h ah (hj.trans jBefore))
      (fun h ah hj => noSearch h ah (hj.trans jBefore))
    cases event : r.events.get? j with
    | none => simpa only [Path.stateAt,event] using old
    | some move =>
      obtain ⟨action,t⟩ := move
      have after : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
      rw [after]
      by_cases service : action = .internal i ()
      · subst action
        exact empty_slot_after_nonsearching_service run event old (counts j aj jBefore)
          (fun p l f tail => noSearch j aj jBefore t p l f tail event)
      · exact (network_testing_unchanged (run.2 j _ _ event) service).trans old

/-- A physical Report certifies that its sender's current probe has
finished. Any later physical Test from that node requires a new
searching Initiate in between while the probe accounting is sound. -/
theorem report_then_test_requires_searching_installation
    (run : r.IsExecution (network G)) {a b e p value tag core t u}
    (ordered : a < b)
    (report : r.events.get? a = some (.send e (.report value),t))
    (test : r.events.get? b = some (.send p (.test tag core),u))
    (owner : G.source p = G.source e)
    (counts : ∀ j, a < j → j < b → ProbeMessageInvariant G (r.stateAt j)) :
    ∃ j, a < j ∧ j < b ∧ ∃ x q l f tail,
      r.events.get? j = some (.internal (G.source e) (),x) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (q,.initiate l f .searching) :: tail := by
  classical
  by_contra! absent
  have empty := (sent_report_has_ready_minimum run report).2.2.1
  have after : r.stateAt (a+1) = t := by simp only [Path.stateAt,report]
  have unchanged : (t (.inl (G.source e))).testing =
      (r.stateAt a (.inl (G.source e))).testing :=
    network_testing_unchanged (run.2 a _ _ report) (fun clash => by cases clash)
  have nextEmpty : (r.stateAt (a+1) (.inl (G.source e))).testing = none := by
    rw [after,unchanged,empty]
  have kept := probe_slot_stays_empty_until_searching_installation run ordered nextEmpty
    (fun j aj jb => counts j aj jb) (fun j aj jb x q l f tail event head =>
      absent j aj jb x q l f tail event head)
  have active := sent_test_matches_slot run test
  rw [owner,kept] at active
  cases active


end DistributedAlgorithms.GHS.Protocol

