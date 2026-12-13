import DistributedAlgorithms.IOA.AsyncCrashFLP

open DistributedAlgorithms.IOA.CrashFLP

#print axioms Protocol.step_other
#print axioms Protocol.steps_commute
#print axioms Protocol.delivery_persists
#print axioms Protocol.no_duplicate_delivery
#print axioms Protocol.sent_to_correct_is_delivered
#print axioms Protocol.admissible_omitting
#print axioms Protocol.bivalent_initial
#print axioms Protocol.same_actor_post_event_color
#print axioms Protocol.bivalent_after_event
#print axioms Protocol.fair_bivalent_execution
#print axioms Protocol.asynchronous_crash_flp
#print axioms Protocol.nontrivial_of_unanimity

open Protocol

private def sendsTwice : Protocol 2 Unit Unit where
  init _ _ := ()
  transition p _ _ := ⟨(), [(p, ()), (p, ())], none⟩

private def inputs : Fin 2 → Bool := fun _ => false

private def tick (p : Fin 2) : Event 2 := ⟨p, none⟩

private def occurrence (i : Nat) : Occurrence 2 := ⟨0, i⟩

private def delivery (i : Nat) : Event 2 := ⟨0, some (occurrence i)⟩

private def sent : Config 2 Unit Unit := sendsTwice.step (sendsTwice.initial inputs) (tick 0)

-- A receive spends the selected index without spending the other occurrence
-- of the very same payload.
private theorem neverReceivedAtSend (i : Nat) : ¬ (sent 0).taken (occurrence i) := by
  change ¬ (False ∨ (none : Option (Occurrence 2)) = some (occurrence i))
  simp

example : (delivery 0).Enabled sent ∧ (delivery 1).Enabled sent :=
  ⟨⟨(), rfl, neverReceivedAtSend 0⟩, ⟨(), rfl, neverReceivedAtSend 1⟩⟩

example : ¬ (delivery 0).Enabled (sendsTwice.step sent (delivery 0)) := by
  rintro ⟨_, _, h⟩
  exact h (sendsTwice.taken_of_delivery sent 0 (occurrence 0))

example : (delivery 1).Enabled (sendsTwice.step sent (delivery 0)) := by
  apply sendsTwice.enabled_persists (c := sent) (e := delivery 1)
  · exact ⟨(), rfl, neverReceivedAtSend 1⟩
  · decide

private def emptyReceives : Schedule 2 :=
  fun t => tick ⟨t % 2, Nat.mod_lt _ (by decide)⟩

/-- Both processes take infinitely many steps, but the run fails to fulfill
the message-delivery requirement and is therefore inadmissible. -/
theorem process_fair_can_starve_messages :
    sendsTwice.Legal (sendsTwice.initial inputs) emptyReceives ∧
      (∀ p, Correct emptyReceives p) ∧
      ¬ sendsTwice.Admissible (sendsTwice.initial inputs) emptyReceives := by
  have live : ∀ p : Fin 2, Correct emptyReceives p := by
    intro p t
    refine ⟨2 * t + p.val, by omega, ?_⟩
    apply Fin.ext
    have hp := p.isLt
    change (2 * t + p.val) % 2 = p.val
    omega
  refine ⟨fun _ => trivial, live, ?_⟩
  intro h
  have pending : (sendsTwice.state (sendsTwice.initial inputs) emptyReceives 1).Pending
      0 (occurrence 0) () := ⟨rfl, neverReceivedAtSend 0⟩
  obtain ⟨t, _, ht⟩ := h.deliveryFair 1 0 (occurrence 0) () (live 0) pending
  have ht' := congrArg Event.delivery ht
  cases ht'

private def singleDecides : Protocol 1 Unit Bool where
  init _ b := b
  transition _ b _ := ⟨b, [], some b⟩

-- For one process, every legal infinite execution decides on its first step.
example (xs : Fin 1 → Bool) (σ : Schedule 1) :
    Decided (singleDecides.state (singleDecides.initial xs) σ 1) (xs 0) := by
  have ha : (σ 0).actor = 0 := Subsingleton.elim _ _
  rw [state_succ, state_zero]
  refine ⟨(σ 0).actor, ?_⟩
  rw [step_actor]
  exact Or.inr (by simp [singleDecides, initial, ha])
