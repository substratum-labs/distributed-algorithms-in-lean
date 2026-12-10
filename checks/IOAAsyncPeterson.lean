import DistributedAlgorithms.IOA.AsyncPetersonTime
import DistributedAlgorithms.IOA.AsyncPetersonElection
import DistributedAlgorithms.PetersonPhase

namespace DistributedAlgorithms.AsyncPeterson

open IOA

section Singleton

private def singletonId (_ : Fin 1) : Nat := 7
private def sent : Local := {initial 7 with outgoing := []}
private def delivered : Local := {sent with incoming := [7]}
private def chosen : Local := ⟨.second 7 7, .chosen, [7], [], false⟩
private def reported : Local := {chosen with status := .reported}
private def sentAgain : Local := {reported with outgoing := []}
private def deliveredAgain : Local := {sentAgain with incoming := [7]}
private def compared : Local := {sentAgain with stage := .compare 7 7 7}
private def retired : Local := {sentAgain with stage := .relay}

private def config (s : Local) (inFlight : List Nat) : Config 1
  | .inl _ => s
  | .inr _ => inFlight

private def singleton : Path (Config 1) (Act 1) := Path.ofList (config (initial 7) []) [
  (.send 0 7, config sent [7]),
  (.receive 0 7, config delivered []),
  (.internal 0 .first, config chosen []),
  (.respond 0 (), config reported []),
  (.send 0 7, config sentAgain [7]),
  (.receive 0 7, config deliveredAgain []),
  (.internal 0 .second, config compared []),
  (.internal 0 .retire, config retired [])]

private theorem present {a : Act 1} {c : PointToPoint.Component (Fin 1) (Fin 1)}
    (h : (PointToPoint.family (endpoints singletonId) c).role a ≠ .absent) :
    (network singletonId).role a ≠ .absent :=
  fun absent => h ((familyRole_absent_iff (PointToPoint.family (endpoints singletonId)) a).1 absent c)

/-- An actual singleton prefix elects when the first received value matches
the current candidate. The receipt travels over the composed FIFO link. -/
theorem singleton_execution : singleton.IsExecution (network singletonId) := by
  refine ⟨?_,?_⟩
  · intro c
    cases c <;> rfl
  intro k a s hit
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,[],rfl,rfl⟩
    · rw [Fin.eq_zero e]
      exact ⟨(.send, 7),rfl,rfl⟩
  · cases hit
    refine ⟨present (c := .inr 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl⟩
    · rw [Fin.eq_zero e]
      exact ⟨(.receive, 7),rfl,rfl,rfl⟩
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,rfl⟩
    · rfl
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rfl
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,[],rfl,rfl⟩
    · rw [Fin.eq_zero e]
      exact ⟨(.send, 7),rfl,rfl⟩
  · cases hit
    refine ⟨present (c := .inr 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl⟩
    · rw [Fin.eq_zero e]
      exact ⟨(.receive, 7),rfl,rfl,rfl⟩
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,rfl⟩
    · rfl
  · cases hit
    refine ⟨present (c := .inl 0) (by decide),?_⟩
    intro c
    rcases c with i | e
    · rw [Fin.eq_zero i]
      exact ⟨rfl,rfl,rfl⟩
    · rfl
  · cases hit

example : singleton.events.get? 3 = some (.respond 0 (),config reported []) := rfl

example (k : Nat) : PointToPoint.sendCount singleton k ≤ 2 := by
  have live : NoStops singleton := by
    intro j i t
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> intro event <;> cases event
  have bound := sends_le_logarithmic (fun {i j} _ => Subsingleton.elim i j)
    singleton_execution live k
  simpa using bound

theorem singleton_fair : singleton.IsFairExecution (tasks singletonId) := by
  refine ⟨singleton_execution,?_⟩
  apply (singleton.fair_iff_of_finite (tasks singletonId) rfl).2
  rintro ⟨c,task⟩ enabled
  have localEnabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints singletonId))
    (PointToPoint.localTasks (endpoints singletonId) (processTasks singletonId)) _ c task).1 enabled
  cases c with
  | inl i =>
    obtain ⟨a,t,member,move⟩ := localEnabled
    change (processTasks singletonId i).member task a at member
    change localStep i retired a t at move
    cases a <;> simp [processTasks] at member
    case send e v =>
      obtain ⟨_,_,tail,waiting,_⟩ := move
      change ([] : List Nat) = v :: tail at waiting
      contradiction
    case internal j c =>
      cases c <;> cases move.2.2
    case respond j u => cases move.2.2.1
  | inr e =>
    change Unit at task
    cases task
    obtain ⟨a,t,⟨v,dec⟩,⟨port,decode,step⟩⟩ := localEnabled
    rw [dec] at decode
    cases Option.some.inj decode
    have empty : ([] : List Nat) = v :: t := ReliableFIFO.step_receive step
    contradiction

example : ∃ k t, singleton.events.get? k = some (.respond 0 (),t) ∧
    ∀ i j s, singleton.events.get? j = some (.respond i (),s) → i = 0 ∧ j = k := by
  have live : NoStops singleton := by
    intro j i t
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> intro event <;> cases event
  obtain ⟨leader,_,_,_,_,everyFair⟩ := election_correct singletonId
    (fun {i j} _ => Subsingleton.elim i j) (top := 0) (fun _ => Nat.le_refl _)
  have same : leader = 0 := Subsingleton.elim _ _
  simpa [same] using everyFair singleton singleton_fair live

#print axioms singleton_fair

#print axioms singleton_execution

end Singleton


section TwoNodes

private theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have bound := i.isLt
  have val : i.val = 0 ∨ i.val = 1 := by omega
  exact val.imp Fin.ext Fin.ext

private def twoIds (i : Fin 2) : Nat :=
  if i = 0 then 7 else 3

private def twoStreams (e : Fin 2) : List Nat :=
  if e = 0 then [7,3,7,7] else [3,7,7,7]

/-- The stable two-node streams include the last repeated candidate that
the lecture variant forwards before retiring. -/
def two_node_certificate : StreamCertificate twoIds where
  stream := twoStreams
  closed i steps := by
    rcases two_cases i with rfl | rfl
    · exact reference_output_of_terminal 7 [3,7,7,7] [7,3,7,7] 5 rfl rfl steps
    · exact reference_output_of_terminal 3 [7,3,7,7] [3,7,7,7] 6 rfl rfl steps

example : (referenceFrame 3 [7,3,7,7] 3).stage = .first 7 := rfl
example : (referenceFrame 3 [7,3,7,7] 4).status = .chosen := rfl

private theorem zero_frame_unselected (steps : Nat) :
    (referenceFrame 7 [3,7,7,7] steps).status = .searching := by
  by_cases earlier : steps ≤ 5
  · exact reference_unselected_before 7 [3,7,7,7] earlier rfl
  · rw [reference_fixed_after 7 [3,7,7,7] (a := 5) rfl (by omega)]
    rfl

/-- In the two-node example any actual announcer is the node born with
ID 3, which adopts candidate 7 in the first phase. -/
theorem two_node_announcer {r : Path (Config 2) (Act 2)}
    (run : r.IsExecution (network twoIds)) (live : NoStops r)
    {j : Nat} {i : Fin 2} {t : Config 2}
    (hit : r.events.get? j = some (.respond i (),t)) : i = 1 := by
  rcases two_cases i with rfl | same
  · exact (announcer_reference_selected (cert := two_node_certificate) run live hit
      (zero_frame_unselected _)).elim
  · exact same

open scoped BigOperators in
example {r : Path (Config 2) (Act 2)} (run : r.IsExecution (network twoIds))
    (live : NoStops r) (k : Nat) : PointToPoint.sendCount r k ≤ 8 := by
  have bound := send_count_le_stream_lengths (cert := two_node_certificate) run live k
  have lengths : (∑ i, (two_node_certificate.stream i).length) = 8 := by decide
  rwa [lengths] at bound

/-- A fair two-node execution elects the receiver that adopts 7, even
though its initial identifier is 3. -/
theorem two_node_fair_election {r : Path (Config 2) (Act 2)}
    (run : r.IsFairExecution (tasks twoIds)) (live : NoStops r) :
    ∃ k t, r.events.get? k = some (.respond 1 (),t) := by
  have distinct : Function.Injective twoIds := by
    intro i j same
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
      first | rfl | contradiction
  have maximum : ∀ i, twoIds i ≤ twoIds 0 := by
    intro i
    rcases two_cases i with rfl | rfl <;> decide
  obtain ⟨leader,_,_,_,_,everyFair⟩ := election_correct twoIds distinct maximum
  obtain ⟨k,t,hit,_⟩ := everyFair r run live
  have same := two_node_announcer run.1 live hit
  exact ⟨k,t,same ▸ hit⟩

#print axioms two_node_fair_election

#print axioms two_node_certificate
#print axioms two_node_announcer

end TwoNodes

#print axioms local_replay
#print axioms link_history_balance
#print axioms stream_conformance
#print axioms sends_refine_stream
#print axioms send_count_le_stream_lengths
#print axioms layoutOfActive
#print axioms physical_phase_halves
#print axioms phase_chain_exists
#print axioms PhaseChain.unique_maximum_match
#print axioms eventually_quiescent
#print axioms quiescent_realizes_streams
#print axioms announcement_matches_phase
#print axioms phase_match_eventually_announces
#print axioms election_correct
#print axioms TimingWalk.length_le
#print axioms timing_deadline_of_service
#print axioms election_within_linear_time
#print axioms election_timeUntil_le
#print axioms certificate_of_phase_chain
#print axioms sends_le_logarithmic
#print axioms DistributedAlgorithms.PetersonPhase.survivors_halve
#print axioms DistributedAlgorithms.PetersonPhase.maximum_survives
#print axioms DistributedAlgorithms.PetersonPhase.adopted_injective
#print axioms DistributedAlgorithms.PetersonPhase.detects_singleton

#print axioms control_status
#print axioms relay_stays_relay
#print axioms processTasks
#print axioms advance_adopts
#print axioms compare_progress

end DistributedAlgorithms.AsyncPeterson
