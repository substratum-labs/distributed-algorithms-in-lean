import DistributedAlgorithms.IOA.AsyncBellmanFordDetector

namespace DistributedAlgorithms.AsyncBellmanFord.Detector

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

abbrev localAt (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)
abbrev transit (s : Config Node Edge) (e : Edge) : List Frame := s (.inr e)

def isWork : Frame → Bool
  | .work _ => true
  | .acknowledgment => false

def isAck : Frame → Bool
  | .acknowledgment => true
  | .work _ => false

def parentRelation (G : Wiring Node Edge) (s : Config Node Edge) (p i : Node) : Prop :=
  ∃ e, G.source e = p ∧ (localAt s i).engagesVia = some e

/-- A sent work message is either in transit, withheld by the engaged
receiver, or accounted for by a pending or in-transit acknowledgment. -/
def returnedCredit (G : Wiring Node Edge) (s : Config Node Edge) (e : Edge) : Nat :=
  (transit s e).countP isWork +
    (if (localAt s (G.target e)).engagesVia = some e then 1 else 0) +
    (localAt s (G.target e)).acknowledgments (G.reverse e) +
    (transit s (G.reverse e)).countP isAck

/-- The detector facts needed at the actual announcement. These obligations
are stated on the actual endpoint and FIFO state for a future preservation proof. -/
structure CreditsGoToRoot (G : Wiring Node Edge) (root : Node) (s : Config Node Edge) : Prop where
  exactCredit : ∀ e, (localAt s (G.source e)).outstanding e = returnedCredit G s e
  ownedByTarget : ∀ i e, (localAt s i).engagesVia = some e → G.target e = i
  rootedOrder : WellFounded (parentRelation G s)
  ownsPending : ∀ e, (localAt s (G.source e)).work.pending e ≠ [] →
    engaged root (G.source e) (localAt s (G.source e))
  ownsDebt : ∀ e, (localAt s (G.source e)).outstanding e > 0 →
    engaged root (G.source e) (localAt s (G.source e))

private theorem noEngagementAtReadyRoot {s : Config Node Edge}
    (credits : CreditsGoToRoot G root s) (ready : readyToReturn G root (localAt s root)) :
    ∀ i, i ≠ root → (localAt s i).engagesVia = none := by
  intro i
  induction i using credits.rootedOrder.induction with
  | h i ih =>
    intro notRoot
    cases eq : (localAt s i).engagesVia with
    | none => rfl
    | some e =>
      have target := credits.ownedByTarget i e eq
      have owes := credits.exactCredit e
      unfold returnedCredit at owes
      rw [target,eq] at owes
      simp only [ite_true] at owes
      have positive : (localAt s (G.source e)).outstanding e > 0 := by omega
      by_cases rootParent : G.source e = root
      · have noDebt := (ready e rootParent).2
        rw [rootParent,noDebt] at positive
        omega
      · have absent := ih (G.source e) ⟨e,rfl,eq⟩ rootParent
        have active := credits.ownsDebt e positive
        simp [engaged,rootParent,absent] at active

/-- If the credit and parent invariants hold, becoming ready to report at
the root implies global work quiescence, including the physical FIFOs. -/
theorem ready_root_no_work {s : Config Node Edge}
    (credits : CreditsGoToRoot G root s) (ready : readyToReturn G root (localAt s root)) :
    ∀ e, (localAt s (G.source e)).work.pending e = [] ∧
      (transit s e).countP isWork = 0 := by
  intro e
  have stopped := noEngagementAtReadyRoot credits ready
  by_cases here : G.source e = root
  · have rootReady := ready e here
    have count := credits.exactCredit e
    rw [here,rootReady.2] at count
    unfold returnedCredit at count
    exact ⟨here.symm ▸ rootReady.1,by omega⟩
  · have idle : ¬ engaged root (G.source e) (localAt s (G.source e)) := by
      simp [engaged,here,stopped _ here]
    have noPending : (localAt s (G.source e)).work.pending e = [] := by
      by_contra work
      exact idle (credits.ownsPending e work)
    have noDebt : (localAt s (G.source e)).outstanding e = 0 := by
      by_contra! nonzero
      exact idle (credits.ownsDebt e (by omega))
    have count := credits.exactCredit e
    rw [noDebt] at count
    unfold returnedCredit at count
    exact ⟨noPending,by omega⟩

/-- The actual completion output has a locally checked precondition. When
credit conservation and the parent order have been established along the
execution, that precondition implies no pending or in-flight work. -/
theorem completion_step_no_work {s t : Config Node Edge} {i : Node}
    (credits : CreditsGoToRoot G root s) (step : (network G root w).step s (.respond i ()) t) :
    i = root ∧ ∀ e, (localAt s (G.source e)).work.pending e = [] ∧ (transit s e).countP isWork = 0 := by
  have localMove : localStep G root w i (localAt s i) (.respond i ()) (localAt t i) := by
    have part : Participates (process G root w i) (localAt s i) (.respond i ()) (localAt t i) :=
      step.2 (.inl i)
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨_,atRoot,_,ready,_,_⟩ := localMove
  exact ⟨atRoot,ready_root_no_work credits (atRoot ▸ ready)⟩

/-- Receiving a physical acknowledgment consumes a real outstanding credit
when the channel and local counters satisfy the credit balance. -/
theorem received_ack_has_credit {s t : Config Node Edge} {e : Edge}
    (balance : ∀ d, (localAt s (G.source d)).outstanding d = returnedCredit G s d)
    (step : (network G root w).step s (.receive e .acknowledgment) t) :
    (localAt s (G.target e)).outstanding (G.reverse e) > 0 := by
  have part : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.receive e .acknowledgment) (transit t e) := step.2 (.inr e)
  have frame : transit s e = .acknowledgment :: transit t e := by
    simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using part
  have credit := balance (G.reverse e)
  rw [G.source_reverse] at credit
  unfold returnedCredit at credit
  rw [G.reverse_reverse,frame,List.countP_cons] at credit
  simp only [isAck,ite_true] at credit
  omega

end DistributedAlgorithms.AsyncBellmanFord.Detector
