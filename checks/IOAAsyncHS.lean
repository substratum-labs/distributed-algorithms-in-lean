import DistributedAlgorithms.IOA.AsyncHSMessages

namespace DistributedAlgorithms.AsyncHS.Checks

open IOA
open scoped DistributedAlgorithms.AsyncHS

private def uid (_ : Fin 1) : Nat := 7
private def leftProbe : HS.Packet := .out 7 0 .left 0
private def rightProbe : HS.Packet := .out 7 0 .right 0

private def point (s : Local) (leftQueue rightQueue : List HS.Packet) : Config 1
  | .inl _ => s
  | .inr (_, .left) => leftQueue
  | .inr (_, .right) => rightQueue

private def initialLocal : Local := initial 7
private def afterLeft : Local :=
  {initialLocal with pending := Function.update initialLocal.pending .left []}
private def afterBoth : Local :=
  {afterLeft with pending := Function.update afterLeft.pending .right []}
private def elected : Local := incoming 7 afterBoth leftProbe
private def reported : Local := {elected with reported := true}
private def finished : Local := incoming 7 reported rightProbe

/-- Both directions use distinct FIFO links even though their destinations coincide. -/
private def oneNode : Path (Config 1) (Act 1) := Path.ofList (point initialLocal [] []) [
  (.send (0, .left) leftProbe, point afterLeft [leftProbe] []),
  (.send (0, .right) rightProbe, point afterBoth [leftProbe] [rightProbe]),
  (.receive (0, .left) leftProbe, point elected [] [rightProbe]),
  (.respond 0 (), point reported [] [rightProbe]),
  (.receive (0, .right) rightProbe, point finished [] [])]

private theorem present {a : Act 1} {c : PointToPoint.Component (Fin 1) (Edge 1)}
    (h : (PointToPoint.family (endpoints uid) c).role a ≠ .absent) :
    (network uid).role a ≠ .absent :=
  fun absent => h ((familyRole_absent_iff (PointToPoint.family (endpoints uid)) a).1 absent c)

theorem oneNode_execution : oneNode.IsExecution (network uid) := by
  refine ⟨?_, ?_⟩
  · intro c
    cases c with
    | inl _ => rfl
    | inr e => obtain ⟨_, d⟩ := e; cases d <;> rfl
  intro k a s hit
  rcases k with _ | _ | _ | _ | _ | k
  · cases hit
    refine ⟨present (c := .inl 0) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨i,d⟩
    · rw [Fin.eq_zero i]
      exact ⟨rfl, rfl, [], rfl, rfl⟩
    · rw [Fin.eq_zero i]
      cases d
      · exact ⟨(.send, leftProbe), rfl, rfl⟩
      · rfl
  · cases hit
    refine ⟨present (c := .inl 0) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨i,d⟩
    · rw [Fin.eq_zero i]
      exact ⟨rfl, rfl, [], rfl, rfl⟩
    · rw [Fin.eq_zero i]
      cases d
      · rfl
      · exact ⟨(.send, rightProbe), rfl, rfl⟩
  · cases hit
    refine ⟨present (c := .inr (0, .left)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨i,d⟩
    · rw [Fin.eq_zero i]
      exact ⟨rfl, rfl⟩
    · rw [Fin.eq_zero i]
      cases d
      · exact ⟨(.receive, leftProbe), rfl, rfl, rfl⟩
      · rfl
  · cases hit
    refine ⟨present (c := .inl 0) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨i,d⟩
    · rw [Fin.eq_zero i]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases d <;> rfl
  · cases hit
    refine ⟨present (c := .inr (0, .right)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨i,d⟩
    · rw [Fin.eq_zero i]
      exact ⟨rfl, rfl⟩
    · rw [Fin.eq_zero i]
      cases d
      · rfl
      · exact ⟨(.receive, rightProbe), rfl, rfl, rfl⟩
  · cases hit

example : queue (oneNode.stateAt 3) (0, .right) = [rightProbe] := rfl

example : (node (oneNode.stateAt 5) 0).reported = true := rfl

example {k : Nat} {t : Config 1} (hit : oneNode.events.get? k = some (.respond 0 (), t)) :
    k = 3 := announce_once oneNode_execution hit (t := point reported [] [rightProbe]) rfl

theorem oneNode_fair : oneNode.IsFairExecution (tasks uid) := by
  refine ⟨oneNode_execution,?_⟩
  apply (oneNode.fair_iff_of_finite (tasks uid) rfl).2
  rintro ⟨c,task⟩ enabled
  have localEnabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints uid))
    (PointToPoint.localTasks (endpoints uid) (processTasks uid)) _ c task).1 enabled
  cases c with
  | inl i =>
    obtain ⟨a,t,member,move⟩ := localEnabled
    change (processTasks uid i).member task a at member
    change localStep uid i finished a t at move
    cases a
    case' send e p => obtain ⟨j,d⟩ := e
    all_goals simp [processTasks] at member
    case send =>
      obtain ⟨_,_,rest,empty,_⟩ := move
      have emptyPort : finished.pending = fun _ => [] := by
        funext side
        cases side <;> simp [finished, reported, elected, afterBoth, afterLeft,
          initialLocal, initial, HS.initial, incoming, HS.receive, leftProbe, rightProbe,
          appendOut, Function.update]
      rw [emptyPort] at empty
      contradiction
    case internal => exact Bool.noConfusion (move.2.2.1.2.2)
    case respond => exact Bool.noConfusion (move.2.2.2.1)
  | inr e =>
    change Unit at task
    cases task
    obtain ⟨a,t,⟨v,dec⟩,⟨port,decode,step⟩⟩ := localEnabled
    rw [dec] at decode
    cases Option.some.inj decode
    have empty : ([] : List HS.Packet) = v :: t := by
      obtain ⟨_,d⟩ := e
      cases d <;> exact ReliableFIFO.step_receive step
    contradiction

example : NoStops oneNode := by
  intro k i t
  rcases k with _ | _ | _ | _ | _ | k <;> intro event <;> cases event

example :
    ∃ j, AnnounceAt oneNode 0 j ∧ ∀ i k, AnnounceAt oneNode i k → i = 0 ∧ k = j :=
  elects_unique_maximum (fun {i j} _ => Subsingleton.elim i j) oneNode_fair
    (by intro k i t; rcases k with _ | _ | _ | _ | _ | k <;> intro event <;> cases event)
    (fun _ => Nat.le_refl _)

example : PointToPoint.sendCount oneNode 5 = 2 := rfl

example (k : Nat) : PointToPoint.sendCount oneNode k ≤ 4 := by
  have bound := sends_le_logarithmic (fun {i j} _ => Subsingleton.elim i j) oneNode_execution k
  simpa using bound

#print axioms reply_invariant
#print axioms successors_card_bound
#print axioms launchBudget_le
#print axioms sending_spends_one
#print axioms sends_add_potential_le
#print axioms sends_le_logarithmic
#print axioms pending_eventually_delivered
#print axioms maximum_short_probe_replies
#print axioms maximum_long_probe_elects
#print axioms short_phase_progress
#print axioms maximum_eventually_elected
#print axioms maximum_eventually_announces
#print axioms elects_unique_maximum
#print axioms oneNode_fair

#print axioms network_invariant
#print axioms announces_maximum
#print axioms announce_once
#print axioms unique_announcement
#print axioms oneNode_execution

end DistributedAlgorithms.AsyncHS.Checks
