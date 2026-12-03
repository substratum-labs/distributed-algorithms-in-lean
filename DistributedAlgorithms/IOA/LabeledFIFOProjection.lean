import DistributedAlgorithms.IOA.LabeledFIFO

/-! Transport of a labeled FIFO's local ordinals to a composed path. -/

namespace DistributedAlgorithms.IOA.LabeledFIFO

open SerialFIFO

variable {W Act M : Type} [Nonempty M]

/-- With one observation per retained event, the projected queue path keeps the
relative order of events and then decodes their labels. -/
noncomputable def linkProjection (r : Path W Act) (decode : Act → Option (Port × M))
    (coord : W → List M) : Path (List M) (Port × M) :=
  portPath decode (r.project (channel decode) coord)

noncomputable def submitted (r : Path W Act) (decode : Act → Option (Port × M))
    (coord : W → List M) (n : Nat) : List M :=
  ReliableFIFO.sent (linkProjection r decode coord) (r.localCount (channel decode) n)

noncomputable def delivered (r : Path W Act) (decode : Act → Option (Port × M))
    (coord : W → List M) (n : Nat) : List M :=
  ReliableFIFO.received (linkProjection r decode coord) (r.localCount (channel decode) n)

variable {r : Path W Act} {decode : Act → Option (Port × M)} {coord : W → List M}

omit [Nonempty M] in
private theorem present_send {a : Act} {m : M} (h : decode a = some (.send, m)) :
    signature (channel decode) a = true := by simp [signature, channel, h]

omit [Nonempty M] in
private theorem present_receive {a : Act} {m : M} (h : decode a = some (.receive, m)) :
    signature (channel decode) a = true := by simp [signature, channel, h]

omit [Nonempty M] in
private theorem retained_strict {i j : Nat} {a : Act} {s : W}
    (lt : i < j) (hit : r.events.get? i = some (a, s))
    (kept : signature (channel decode) a = true) :
    r.localCount (channel decode) i < r.localCount (channel decode) j := by
  have bound : r.localCount (channel decode) (i+1) ≤ r.localCount (channel decode) j :=
    Word.rank_mono _ lt
  have next : r.localCount (channel decode) (i+1) = r.localCount (channel decode) i + 1 := by
    simp [Path.localCount, Word.rank, hit, kept]
  omega

/-- A received occurrence has a strictly earlier matching global submission. -/
theorem projected_receive_cause (exec : (r.project (channel decode) coord).IsExecution (channel decode))
    {i : Nat} {a : Act} {s : W} {m : M}
    (hit : r.events.get? i = some (a, s)) (receive : decode a = some (.receive, m)) :
    ∃ j < i, ∃ b t, r.events.get? j = some (b, t) ∧ decode b = some (.send, m) ∧
      (submitted r decode coord j).length = (delivered r decode coord i).length := by
  have event := (r.project_event_iff (channel decode) coord _ _ _).2
    ⟨i, s, hit, present_receive receive, rfl, rfl⟩
  obtain ⟨k, earlier, b, u, prior, send, rank⟩ :=
    receive_has_earlier_send exec event receive
  obtain ⟨j, t, global, _, atCount, _⟩ :=
    (r.project_event_iff (channel decode) coord _ _ _).1 prior
  have before : j < i := by
    by_contra! order
    have mono : r.localCount (channel decode) i ≤ r.localCount (channel decode) j :=
      Word.rank_mono _ order
    omega
  exact ⟨j, before, b, t, global, send, by simpa [submitted, delivered, linkProjection, atCount] using rank⟩

/-- A submitted occurrence has a strictly later matching global delivery under
fairness of the projected link. -/
theorem projected_send_delivery {receiveLabel : M → Act}
    {decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)}
    (fair : (r.project (channel decode) coord).IsFairExecution
      (deliveryTask decode receiveLabel decodesReceive))
    {i : Nat} {a : Act} {s : W} {m : M}
    (hit : r.events.get? i = some (a, s)) (send : decode a = some (.send, m)) :
    ∃ j > i, ∃ b t, r.events.get? j = some (b, t) ∧ decode b = some (.receive, m) ∧
      (delivered r decode coord j).length = (submitted r decode coord i).length := by
  have event := (r.project_event_iff (channel decode) coord _ _ _).2
    ⟨i, s, hit, present_send send, rfl, rfl⟩
  obtain ⟨k, later, b, u, next, receive, rank⟩ :=
    send_eventually_received fair event send
  obtain ⟨j, t, global, _, atCount, _⟩ :=
    (r.project_event_iff (channel decode) coord _ _ _).1 next
  have after : i < j := by
    by_contra! order
    have mono : r.localCount (channel decode) j ≤ r.localCount (channel decode) i :=
      Word.rank_mono _ order
    omega
  exact ⟨j, after, b, t, global, receive, by simpa [submitted, delivered, linkProjection, atCount] using rank⟩

/-- Distinct submissions on a link have strictly increasing ranks. -/
theorem projected_send_rank_strict (exec : (r.project (channel decode) coord).IsExecution (channel decode))
    {i j : Nat} {a : Act} {s : W} {m : M}
    (lt : i < j) (hit : r.events.get? i = some (a, s)) (send : decode a = some (.send, m)) :
    (submitted r decode coord i).length < (submitted r decode coord j).length := by
  have sig := present_send send
  have event := (r.project_event_iff (channel decode) coord _ _ _).2 ⟨i, s, hit, sig, rfl, rfl⟩
  have decoded := (decode_event_iff exec.2).2 ⟨a, event, send⟩
  exact ReliableFIFO.send_rank_strict (retained_strict (r := r) lt hit sig) decoded

/-- Distinct deliveries on a link have strictly increasing ranks. -/
theorem projected_receive_rank_strict
    (exec : (r.project (channel decode) coord).IsExecution (channel decode))
    {i j : Nat} {a : Act} {s : W} {m : M}
    (lt : i < j) (hit : r.events.get? i = some (a, s)) (receive : decode a = some (.receive, m)) :
    (delivered r decode coord i).length < (delivered r decode coord j).length := by
  have sig := present_receive receive
  have event := (r.project_event_iff (channel decode) coord _ _ _).2 ⟨i, s, hit, sig, rfl, rfl⟩
  have decoded := (decode_event_iff exec.2).2 ⟨a, event, receive⟩
  exact ReliableFIFO.receive_rank_strict (retained_strict (r := r) lt hit sig) decoded

end DistributedAlgorithms.IOA.LabeledFIFO
