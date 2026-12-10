import DistributedAlgorithms.IOA.AsyncGHSNetwork

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]
variable {G : Links Node Port}

private theorem wake_retains_outgoing {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {packet : Packet} (queued : (p,packet) ∈ s.outbox) :
    (p,packet) ∈ (wake ports w s).outbox := by
  unfold wake
  split
  · split
    · exact queued
    · exact List.mem_append_left _ queued
  · exact queued

private theorem local_outbox_removes_only_sent
    {i : Node} {s t : State Port} {a : Action Node Port} {p : Port} {packet : Packet}
    (step : localStep G i s a t) (queued : (p,packet) ∈ s.outbox) :
    (p,packet) ∈ t.outbox ∨ a = .send p packet := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact Or.inl queued
    · exact Or.inl (wake_retains_outgoing queued)
  | internal j x =>
    cases x
    have empty := step.2.2.2.2.1
    simp [empty] at queued
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact Or.inl queued
  | send e payload =>
    obtain ⟨_,_,tail,head,rfl⟩ := step
    rw [head] at queued
    rcases List.mem_cons.mp queued with same | still
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact Or.inr rfl
    · exact Or.inl still

variable [DecidableEq Node]

private theorem network_outbox_removes_only_sent
    {i : Node} {s t : Config Node Port} {a : Action Node Port} {p : Port} {packet : Packet}
    (step : (network G).step s a t) (queued : (p,packet) ∈ (s (.inl i)).outbox) :
    (p,packet) ∈ (t (.inl i)).outbox ∨ a = .send p packet := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · exact Or.inl (part.symm ▸ queued)
  · exact local_outbox_removes_only_sent part queued

/-- An earlier queued payload that is absent at a later index must have
been physically sent in between, on the matching direction. -/
theorem outgoing_disappearance_has_send
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network G))
    {i : Node} {p : Port} {packet : Packet} {m n : Nat} (before : m ≤ n)
    (queued : (p,packet) ∈ (r.stateAt m (.inl i)).outbox)
    (absent : (p,packet) ∉ (r.stateAt n (.inl i)).outbox) :
    ∃ j, m ≤ j ∧ j < n ∧ ∃ t, r.events.get? j = some (.send p packet,t) := by
  induction before with
  | refl => exact (absent queued).elim
  | @step k before ih =>
    by_cases older : (p,packet) ∈ (r.stateAt k (.inl i)).outbox
    · cases event : r.events.get? k with
      | none => exact (absent (by simpa only [Path.stateAt,event] using older)).elim
      | some hit =>
        obtain ⟨a,t⟩ := hit
        rcases network_outbox_removes_only_sent (run.2 k a t event) older with still | rfl
        · exact (absent (by simpa only [Path.stateAt,event] using still)).elim
        · exact ⟨k,before,Nat.lt_succ_self k,t,event⟩
    · obtain ⟨j,first,last,t,sent⟩ := ih older
      exact ⟨j,first,last.trans (Nat.lt_succ_self k),t,sent⟩


end DistributedAlgorithms.GHS.Protocol

