import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

omit [DecidableEq Node] in
private theorem mapped_count_zero (msg : Packet) (selects : Packet → Bool)
    (ignored : selects msg = false) (ports : List Port) (q : Port) :
    (portPayloads q (ports.map fun p => (p,msg))).countP selects = 0 := by
  apply List.countP_eq_zero.mpr
  intro a member
  obtain ⟨entry, inList, payload⟩ := List.mem_filterMap.mp member
  obtain ⟨p, _, eq⟩ := List.mem_map.mp inList
  rw [← eq] at payload
  by_cases same : p = q <;> simp [same] at payload
  subst a
  simp [ignored]

omit [DecidableEq Node] [DecidableEq Port] in
private theorem relay_parts (s : State Port) :
    (relayReport s).status = s.status ∧ (relayReport s).testing = s.testing ∧
    (relayReport s).inbox = s.inbox ∧
    ((relayReport s).outbox = s.outbox ∨
      ∃ p v, (relayReport s).outbox = s.outbox ++ [(p,.report v)]) := by
  unfold relayReport
  split
  · split
    · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩
    · exact ⟨rfl,rfl,rfl,Or.inr ⟨_,_,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,Or.inl rfl⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_effect (ports : List Port) (w : Port → Nat) (s : State Port) :
    ∃ slot : Option Port,
      (probe ports w s).testing = slot ∧
      (probe ports w s).status = s.status ∧ (probe ports w s).inbox = s.inbox ∧
      (∀ q, slot = some q → q ∈ ports ∧ s.status q = .basic) ∧
      (∀ q, slot = some q →
        (probe ports w s).outbox = s.outbox ++ [(q,.test s.level s.core)]) ∧
      (slot = none → (probe ports w s).outbox = s.outbox ∨
        ∃ p v, (probe ports w s).outbox = s.outbox ++ [(p,.report v)]) := by
  unfold probe
  split
  · have h := relay_parts {s with testing := none}
    refine ⟨none, h.2.1, h.1, h.2.2.1, ?_, ?_, fun _ => h.2.2.2⟩
    · intro _ bad
      cases bad
    · intro _ bad
      cases bad
  · rename_i q picked
    refine ⟨some q, rfl, rfl, rfl, ?_, ?_, fun bad => by cases bad⟩
    · intro d eq
      obtain rfl := Option.some.inj eq
      have h := List.mem_filter.mp (least_spec w picked).1
      exact ⟨h.1, beq_iff_eq.mp h.2⟩
    · intro d eq
      obtain rfl := Option.some.inj eq
      rfl

/-- A searching Initiate does not discharge old probe traffic. Its only
change to the logical probe count is one new Test if it selects a port. -/
theorem searching_initiate_probe_count_delta
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate level core .searching) :: tail)
    (q : Port) :
    probeMessages G t q = probeMessages G (r.stateAt n) q +
      (if G.source q = i ∧ (t (.inl i)).testing = some q then 1 else 0) := by
  let s := r.stateAt n
  have step := run.2 n _ t event
  let children := (G.incident i).filter fun e => e != p && (s (.inl i)).status e == .branch
  let setup : State Port := {s (.inl i) with
    inbox := tail
    phase := .searching
    level := level
    core := some core
    parent := some p
    bestHop := none
    bestWeight := none
    reportsDue := (s (.inl i)).reportsDue + children.length
    outbox := (s (.inl i)).outbox ++ children.map (fun q => (q,.initiate level core .searching))}
  have after : (t (.inl i) : State Port) = probe (G.incident i) G.weight setup :=
    service_head_effect run.2 event head
  obtain ⟨slot, testSlot, statusSame, inboxSame, valid, testOut, noTestOut⟩ :=
    probe_effect (G.incident i) G.weight setup
  have inbox : (t (.inl i)).inbox = tail := by rw [after, inboxSame]
  have slots : (t (.inl i)).testing = slot := by rw [after, testSlot]
  have status (j : Node) : (t (.inl j)).status = (s (.inl j)).status := by
    by_cases here : i = j
    · subst j
      rw [after, statusSame]
    · rw [internal_other_node G step here]
  have localSelected (q : Port) (picked : slot = some q) :
      G.source q = i ∧ (s (.inl i)).status q = .basic := by
    obtain ⟨incident, basic⟩ := valid q picked
    exact ⟨(G.incident_exact i q).mp incident,basic⟩
  have count (q : Port) (selects : Packet → Bool)
      (ignoreInit : selects (.initiate level core .searching) = false)
      (ignoreReport : ∀ v, selects (.report v) = false) :
      countOn G t q selects =
        countOn G s q selects + (if slot = some q ∧ selects (.test level (some core)) = true then 1 else 0) := by
    let extra := if slot = some q ∧ selects (.test level (some core)) = true then 1 else 0
    have baseCount : (portPayloads q setup.outbox).countP selects =
        (portPayloads q (s (.inl i)).outbox).countP selects := by
      have noneBroadcast := mapped_count_zero (.initiate level core .searching) selects ignoreInit children q
      change (portPayloads q ((s (.inl i)).outbox ++ children.map (fun p => (p,.initiate level core .searching)))).countP
        selects = _
      simp only [portPayloads, List.filterMap_append, List.countP_append]
      change _ + (portPayloads q (children.map (fun p => (p,.initiate level core .searching)))).countP selects = _
      rw [noneBroadcast, Nat.add_zero]
    have outbox : (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (r.stateAt n (.inl (G.source q))).outbox).countP selects + extra := by
      by_cases here : i = G.source q
      · rw [← here, after]
        change (portPayloads q _).countP selects = (portPayloads q (s (.inl i)).outbox).countP selects + _
        unfold extra
        cases selected : slot with
        | none =>
          rcases noTestOut selected with unchanged | ⟨d,v,report⟩
          · rw [unchanged, baseCount]
            simp
          · rw [report]
            have zero := mapped_count_zero (.report v) selects (ignoreReport v) [d] q
            change (portPayloads q (setup.outbox ++ [((d : Port), .report v)])).countP selects = _
            simp only [portPayloads, List.filterMap_append, List.countP_append]
            change (portPayloads q setup.outbox).countP selects +
              (portPayloads q ([(d,.report v)] : List (Port × Packet))).countP selects = _
            change (portPayloads q ([(d,.report v)] : List (Port × Packet))).countP selects = 0 at zero
            rw [baseCount, zero]
            simp [s, portPayloads]
        | some d =>
          rw [testOut d selected]
          change (portPayloads q (setup.outbox ++ [(d,.test level (some core))])).countP selects = _
          simp only [portPayloads, List.filterMap_append, List.countP_append]
          change (portPayloads q setup.outbox).countP selects +
            (portPayloads q ([(d,.test level (some core))] : List (Port × Packet))).countP selects = _
          rw [baseCount]
          by_cases addressed : d = q <;> simp [portPayloads, addressed, List.countP_cons]
      · rw [internal_other_node G step here]
        have off : slot ≠ some q := fun eq => here (localSelected q eq).1.symm
        simp [extra, off]
    simpa [extra, ignoreInit] using serviced_head_count G run event head inbox q selects extra outbox
  have newCount (q : Port) :
      probeMessages G t q = probeMessages G s q + (if slot = some q then 1 else 0) := by
    have tests := count q testPacket rfl (fun _ => rfl)
    have backwards := count (G.reverse q) testPacket rfl (fun _ => rfl)
    have replies := count (G.reverse q) testReply rfl (fun _ => rfl)
    simp [testPacket] at tests backwards
    simp [testReply] at replies
    have active (p : Port) (chosen : slot = some p) :
        (s (.inl (G.source p))).status p ≠ .rejected := by
      obtain ⟨src, basic⟩ := localSelected p chosen
      have nodeEq : (s (.inl (G.source p)) : State Port) = s (.inl i) :=
        congrArg (fun j : Node => (s (.inl j) : State Port)) src
      rw [nodeEq, basic]
      simp
    have remote :
        (s (.inl (G.source (G.reverse q))) : State Port) = s (.inl (G.target q)) :=
      congrArg (fun j : Node => (s (.inl j) : State Port)) (G.source_reverse q)
    have forwardPart :
        (if (s (.inl (G.source q))).status q = .rejected then 0 else countOn G t q testPacket) =
          (if (s (.inl (G.source q))).status q = .rejected then 0 else countOn G s q testPacket) +
            (if slot = some q then 1 else 0) := by
      by_cases chosen : slot = some q
      · simp [chosen, active q chosen, tests]
      · simp [chosen] at tests ⊢
        rw [tests]
    have reversePart :
        (if (s (.inl (G.source (G.reverse q)))).status (G.reverse q) = .rejected
          then countOn G t (G.reverse q) testPacket else 0) =
        (if (s (.inl (G.source (G.reverse q)))).status (G.reverse q) = .rejected
          then countOn G s (G.reverse q) testPacket else 0) := by
      by_cases chosen : slot = some (G.reverse q)
      · simp [active _ chosen]
      · simp [chosen] at backwards
        rw [backwards]
    simp only [probeMessages, status, forwardPart, replies, ← remote, reversePart]
    omega
  rw [newCount, slots]
  by_cases picked : slot = some q
  · simp [s,picked,(localSelected q picked).1]
  · simp [s,picked]

/-- For a searching Initiate, preservation is equivalent to having no
previous live slot on an actual local port. -/
theorem searching_initiate_preserves_iff_no_owned_slot
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate level core .searching) :: tail)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t ↔
      ∀ q, G.source q = i → (r.stateAt n (.inl i)).testing ≠ some q := by
  constructor
  · intro after q here old
    have delta := searching_initiate_probe_count_delta G run event head q
    rw [after q,before q,here,ite_eq_left old] at delta
    simp only [true_and] at delta
    omega
  · intro empty q
    rw [searching_initiate_probe_count_delta G run event head,before q]
    by_cases here : G.source q = i
    · rw [here,ite_eq_right (empty q here)]
      simp
    · simp only [here,false_and,ite_false,Nat.add_zero]
      rw [internal_other_node G (run.2 n _ t event) (Ne.symm here)]

/-- A searching Initiate replaces fragment metadata and starts a new search
from an empty old test slot. -/
theorem searching_initiate_preserves_of_empty_slot
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate level core .searching) :: tail)
    (empty : (r.stateAt n (.inl i)).testing = none)
    (before : ProbeMessageInvariant G (r.stateAt n)) : ProbeMessageInvariant G t :=
  (searching_initiate_preserves_iff_no_owned_slot G run event head before).2
    (fun q _ => by simp [empty])


end DistributedAlgorithms.GHS.Protocol

