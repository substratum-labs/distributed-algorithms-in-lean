# Chapter 14 · Processes linked by channels

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Specify reliability, ordering and delivery fairness separately.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/14"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 37 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[14.1.1–3 · Processes and directed channels](#section-14-1) · [14.1.4 · Reliable FIFO on a single link](#section-14-2) · [14.1.5 · Communication and elapsed time](#section-14-3) · [14.2 · Broadcast systems](#section-14-4) · [14.3 · Multicast systems](#section-14-5) · [14.4 · Sources and verified conventions](#section-14-6)

<a id="section-14-1"></a>

## 14.1.1–3 · Processes and directed channels

Each edge has a source and destination and its own FIFO queue. A send is controlled by the source and accepted by the link. A receive is controlled by the link and accepted by the destination. Each endpoint supplies an I/O automaton with this signature. Its own internal actions are private. The product allows arbitrary interleaving of enabled events and requires every participant to take the same labeled step. [Compose the components](../DistributedAlgorithms/IOA/PointToPoint.lean#L101)

Hiding sends and receives gives the user-visible service word. Invocations, responses, and stop inputs remain visible. A stop input has the effect specified by the endpoint. For a crash-stop endpoint it disables later controlled actions, while the I/O automaton can still accept a delivery. The guarantee here is a channel receive event, independent of any subsequent application processing. [Hide the link actions](../DistributedAlgorithms/IOA/PointToPoint.lean#L133) [Retain stop inputs](../DistributedAlgorithms/IOA/PointToPoint.lean#L152)

<a id="section-14-2"></a>

## 14.1.4 · Reliable FIFO on a single link

A send appends its payload to an initially empty queue. A receive removes the head and reports its payload. At every boundary the received payloads followed by the queue give the full sent prefix. Each receive therefore has an earlier same-payload send at the same ordinal position. Both ranks increase strictly along their respective occurrences, so repeated payloads neither collapse into one delivery nor change the order. [Account for the queue](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L53) [Find the earlier send](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L332) [Check send rank](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L359) [Check receive rank](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L369)

A nonempty queue enables the receive task. Under weak task fairness, every sent occurrence is eventually received at its rank. A chosen message has only finitely many predecessors. Each head removal shortens that list, while new sends join the tail. This works for finite and infinite executions. The Lean task uses an inhabitant of the message type to witness that its receive class is nonempty. [Check enabledness](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L95) [Remove preceding messages](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L246) [Deliver one send occurrence](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L378) [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=36)

In the composed network, the local projection retains the exact send and receive labels and their global positions. A global execution gives queue balance and earlier-send causality on each link. A fair global execution also yields a later matching delivery on that link. Counting occurrences distinguishes no loss (every send has a match), no duplication (no send is matched twice), and FIFO order (the matches preserve order). [Project a fair link execution](../DistributedAlgorithms/IOA/PointToPoint.lean#L213) [Check the global queue](../DistributedAlgorithms/IOA/PointToPoint.lean#L247) [Find a global cause](../DistributedAlgorithms/IOA/PointToPoint.lean#L284) [Find the matching global delivery](../DistributedAlgorithms/IOA/PointToPoint.lean#L261)

<a id="section-14-3"></a>

## 14.1.5 · Communication and elapsed time

Count each send by its event occurrence. Sending the same payload twice contributes two events. To observe the system as a user, hide the link actions. Keep the complete execution when counting communication. An event index records order and counts transitions. Elapsed time needs a separate clock and delay assumptions.

For every event-count bound, Lean constructs a fair FIFO execution with a send at index zero and no receive at or before the bound. It sends a finite batch and then drains the queue. Every copy is received, and the empty final queue disables the receive task. [Check each link step](../DistributedAlgorithms/IOA/FIFODelay.lean#L42) [Check fairness of the drained run](../DistributedAlgorithms/IOA/FIFODelay.lean#L59) [Refute a uniform bound](../DistributedAlgorithms/IOA/FIFODelay.lean#L69) [Count one send in the actual interleaving](../DistributedAlgorithms/IOA/PointToPoint.lean#L177)

<a id="section-14-4"></a>

## 14.2 · Broadcast systems

A broadcast is one submission to every node in a finite population. The sender is included in this model, and even self-delivery goes through a queue. Each ordered sender–receiver pair has a separate FIFO. In a weakly fair product execution, every receiver has exactly one matching delivery, with the same payload and pairwise ordinal. Endpoint input receptiveness permits channel delivery to stopped processes. Application processing remains governed by the endpoint. [Deliver a broadcast to every node](../DistributedAlgorithms/IOA/Multicast.lean#L408)

FIFO constrains messages from one sender to one receiver. A fair execution of two broadcasts lets the two receivers observe opposite sender orders. Ordering across different senders requires an additional protocol or specification. [Check the fair execution with opposite orders](../DistributedAlgorithms/IOA/MulticastExamples.lean#L156)

One submission counts as one event. It changes one queue per recipient in that step, so for an all-node broadcast the fanout equals the number of nodes. A point-to-point implementation would have to account for its own sends. Fairness gives no uniform event-count or elapsed-time bound. [Count the submission](../DistributedAlgorithms/IOA/Multicast.lean#L242) [Count the affected queues](../DistributedAlgorithms/IOA/Multicast.lean#L264)

<a id="section-14-5"></a>

## 14.3 · Multicast systems

A multicast names a finite set of recipients. Each addressed queue accepts the same submission event, once. An empty set changes no queue, and a self-recipient is allowed. Each receive has a unique earlier cause that names the recipient. Each addressed receiver gets its matching occurrence under weak fairness. Order within each sender–receiver pair follows the submission ranks. [Compose processes and pairwise queues](../DistributedAlgorithms/IOA/Multicast.lean#L183) [Check the queue updates](../DistributedAlgorithms/IOA/Multicast.lean#L250) [Trace a receipt to its submission](../DistributedAlgorithms/IOA/Multicast.lean#L320) [Deliver to a selected receiver](../DistributedAlgorithms/IOA/Multicast.lean#L379) [Preserve order on a pair](../DistributedAlgorithms/IOA/Multicast.lean#L344)

Compatibility holds even for an infinite population because each submission has finitely many listeners. The occurrence ranks use a nonempty message type. The fairness theorem also assumes a countable population. A finite population permits the all-node broadcast specialization.

<a id="section-14-6"></a>

## 14.4 · Sources and verified conventions

The chapter outline follows the publisher's section list. The original guides use the pairwise FIFO and finite-recipient models from MIT Class 8. The authorized chapter preview describes the network models at a high level. Compare the exact printed formulations of the properties and complexity measures in §§14.1.4–5 and 14.2.4–5, and the printed self-delivery conventions, against the full text. Standalone exercises are deferred. [Publisher section list](https://www.educate.elsevier.com/book/details/9781558603486) · [MIT Class 8](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f1027d3fe91ba65a9e77e8f5695e2b3f_MIT6_852JF09_lec08.pdf#page=37) · [Authorized chapter preview](https://www.oreilly.com/library/view/distributed-algorithms/9781558603486/OEBPS/B9781558603486500146.htm)

<a id="asynchronous-point-to-point"></a>

## §14.1 · Composing a send/receive network · How does fairness of the network deliver a message on one link?

Select the events of one edge without losing their global positions. The local channel proof gives a matching delivery, and projection identifies where that event occurs in the original interleaving.

#### compatible

Every label has at most one controller and one listener. An internal label has no listener, and receivers of controlled labels accept them as inputs.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L101)

```lean
/-- Every label has at most one controller and one listener, even when the
underlying graph is infinite. Thus each label has finite participation. -/
theorem compatible (P : Endpoints G State M Input Output Local) : FamilyCompatible (family P) where
  pairwise c d ne a := by
    rw [family_role, family_role]
    refine ⟨?_, other_absent ne, other_absent (Ne.symm ne)⟩
    intro hc hd
    rw [output_iff] at hc hd
    exact ne (congrArg Prod.fst (Option.some.inj (hc.symm.trans hd)))
  finite_participation a := by
    refine ⟨((control G a).map Prod.fst).toList ++ (listener G a).toList, ?_⟩
    intro c
    rw [family_role]
    cases owned : control G a with
    | none => simp [role, owned]
    | some pair =>
      rcases pair with ⟨owner, kind⟩
      have hk : kind = .output ∨ kind = .internal := by
        cases a <;> simp_all [control]
      rcases hk with rfl | rfl <;> simp [role, owned] <;> grind
```

#### portPath_execution

Decoding preserves the execution's indices and queue states and translates each legal action to its single-link step.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFO.lean#L167)

```lean
/-- Initialized executions transfer from `channel decode` to `SerialFIFO.single M`. -/
theorem portPath_execution {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {r : Path (List M) Act}
    (exec : r.IsExecution (channel decode)) :
    (portPath decode r).IsExecution (SerialFIFO.single M) := by
  refine ⟨?_, portPath_legal exec.2⟩
  have hstart : r.start = [] := exec.1
  change (SerialFIFO.single M).initial r.start
  rw [hstart]
  simp [SerialFIFO.single, SerialFIFO.channel]
```

#### link_fair

Keep only the events of this edge. The family projection theorem ensures that the projected execution is fair for its delivery task.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L213)

```lean
/-- Fairness of the actual network path projects to fairness of this link. -/
theorem link_fair (r : Path Config Act) (e : Edge) (run : r.IsFairExecution (tasks P processTasks)) :
    (linkPath r e).IsFairExecution
      (LabeledFIFO.deliveryTask (port e) (.receive e) (port_receive e)) :=
  family_fair_execution_projection (compatible P) (localTasks P processTasks) r run (.inr e)
```

#### portPath_fairExecution

Every payload has a label for its receive action, so a labeled receive is enabled exactly when the queue is nonempty.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFO.lean#L204)

```lean
/-- Fair executions transfer from `deliveryTask` to `ReliableFIFO.receiveTask M`. -/
theorem portPath_fairExecution {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {receiveLabel : M → Act}
    {decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)}
    {r : Path (List M) Act}
    (fairExec : r.IsFairExecution (deliveryTask decode receiveLabel decodesReceive)) :
    (portPath decode r).IsFairExecution (ReliableFIFO.receiveTask M) :=
  ⟨portPath_execution fairExec.1, portPath_fair fairExec.2⟩
```

#### link_queue_balance

The link state at a global boundary is the state of the projected path at its retained-event count.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L247)

```lean
/-- Queue balance holds at the original global boundary, without fairness. -/
theorem link_queue_balance (r : Path Config Act) (e : Edge) (run : r.IsExecution (network P)) (n : Nat) :
    linkReceived r e n ++ (show List M from r.stateAt n (.inr e)) = linkSent r e n := by
  have exec : (linkPath r e).IsExecution (fifo e) :=
    family_execution_projection (compatible P) r run (.inr e)
  have globalStep {s a t} (h : (network P).step s a t) :
      Participates (fifo e) (s (.inr e)) a (t (.inr e)) := h.2 (.inr e)
  have state : (linkPath r e).stateAt (r.localCount (fifo e) n) = r.stateAt n (.inr e) :=
    Path.project_stateAt (coord := fun s : Config => s (.inr e)) run.2 globalStep n
  have proved := ReliableFIFO.queue_balance (LabeledFIFO.portPath_execution exec)
    (r.localCount (fifo e) n)
  rw [LabeledFIFO.portPath_stateAt, state] at proved
  exact proved
```

#### network_receive_has_earlier_send

The link proof identifies a send with the same payload and ordinal. Its source index precedes the receive in the global path.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L284)

```lean
/-- Safety gives an actual earlier send on the same directed edge. -/
theorem network_receive_has_earlier_send (r : Path Config Act) (e : Edge) (run : r.IsExecution (network P))
    {n : Nat} {m : M} {s} (event : r.events.get? n = some (.receive e m, s)) :
    ∃ k < n, ∃ t, r.events.get? k = some (.send e m, t) ∧
      (linkSent r e k).length = (linkReceived r e n).length := by
  have exec : (linkPath r e).IsExecution (fifo e) :=
    family_execution_projection (compatible P) r run (.inr e)
  have projected : (linkPath r e).events.get? (r.localCount (fifo e) n) =
      some (.receive e m, s (.inr e)) :=
    (r.project_event_iff (fifo e) (fun s => s (.inr e)) _ _ _).2
    ⟨n, s, event, link_receive_present e m, rfl, rfl⟩
  obtain ⟨j, hj, a, q, he, decode, rank⟩ :=
    LabeledFIFO.receive_has_earlier_send exec projected (port_receive e m)
  have action := port_sending e decode
  subst a
  obtain ⟨k, t, hit, _, index, _⟩ := (r.project_event_iff (fifo e) (fun s => s (.inr e)) ..).1 he
  have before : k < n := by
    by_contra! after
    have mono : r.localCount (fifo e) n ≤ r.localCount (fifo e) k := Word.rank_mono _ after
    omega
  exact ⟨k, before, t, hit, by simpa [linkReceived, linkSent, index] using rank⟩
```

#### network_send_eventually_received

Project a fair execution to the edge, find the matching receive, and lift its original event index back to the network path.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L261)

```lean
/-- The receive that fairness supplies is an actual later global event.
Payload and ordinal agree, even when unrelated network traffic interleaves. -/
theorem network_send_eventually_received (r : Path Config Act) (e : Edge) (run : r.IsFairExecution (tasks P processTasks))
    {n : Nat} {m : M} {s} (event : r.events.get? n = some (.send e m, s)) :
    ∃ k > n, ∃ t, r.events.get? k = some (.receive e m, t) ∧
      (linkReceived r e k).length = (linkSent r e n).length := by
  have projected : (linkPath r e).events.get? (r.localCount (fifo e) n) =
      some (.send e m, s (.inr e)) :=
    (r.project_event_iff (fifo e) (fun s => s (.inr e)) _ _ _).2
    ⟨n, s, event, link_send_present e m, rfl, rfl⟩
  obtain ⟨j, hj, a, q, he, decode, rank⟩ :=
    LabeledFIFO.send_eventually_received (link_fair P processTasks r e run)
      projected (show port e (.send e m : Act) = some (.send, m) by simp [port])
  have action := port_receiving e decode
  subst a
  obtain ⟨k, t, hit, _, index, _⟩ := (r.project_event_iff (fifo e) (fun s => s (.inr e)) ..).1 he
  have after : n < k := by
    by_contra! before
    have mono : r.localCount (fifo e) k ≤ r.localCount (fifo e) n := Word.rank_mono _ before
    omega
  exact ⟨k, after, t, hit, by simpa [linkReceived, linkSent, index] using rank⟩
```

#### service_observable

The service word removes sends and receives from the observable network word. Hiding retains the underlying steps.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L133)

```lean
/-- Hiding changes observability, while the original execution remains available
for communication accounting. -/
theorem service_observable (P : Endpoints G State M Input Output Local)
    (r : Path ((c : Component Node Edge) → LocalState State M c) Act) :
    r.observable (service P) =
      (r.observable (network P)).filter (fun a => !communication a) := by
  unfold Path.observable Word.filter
  rw [Word.filterMap_filterMap]
  congr 1
  funext a
  cases hr : (network P).role a <;> cases hh : communication a <;>
    simp [service, hide, external, hr, hh, Option.guard]
```

#### stop_visible

A stop is an input of the named process and remains visible on the service interface.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L152)

```lean
/-- Stop inputs stay visible when the communication labels are hidden. -/
theorem stop_visible (P : Endpoints G State M Input Output Local) (i : Node) :
    external (service P) (.stop i) = true := by
  have shape (c : Component Node Edge) :
      (family P c).role (.stop i) = if c = .inl i then .input else .absent := by
    rw [family_role]
    unfold role
    simp [control, listener, eq_comm]
  have actual : (network P).role (.stop i) = .input := by
    classical
    change familyRole (family P) (.stop i) = .input
    unfold familyRole
    have noOutput : ¬ ∃ c, (family P c).role (.stop i) = .output := by
      rintro ⟨c, eq⟩
      rw [shape] at eq
      split at eq <;> cases eq
    have noInternal : ¬ ∃ c, (family P c).role (.stop i) = .internal := by
      rintro ⟨c, eq⟩
      rw [shape] at eq
      split at eq <;> cases eq
    have input : ∃ c, (family P c).role (.stop i) = .input := ⟨.inl i, by simp [shape]⟩
    simp [noOutput, noInternal, input]
  simp [service, external, hide, actual, communication]
```

#### sendCount_at_send

Each send adds one to the global prefix count, even when several messages have identical payloads.

[Lean source](../DistributedAlgorithms/IOA/PointToPoint.lean#L177)

```lean
theorem sendCount_at_send {W : Type} {r : Path W Act} {n : Nat} {e : Edge} {m : M} {t : W}
    (event : r.events.get? n = some (.send e m, t)) :
    sendCount r (n + 1) = sendCount r n + 1 := by
  unfold sendCount
  simp [Word.count_succ, event]
```

<a id="fifo-occurrence-delivery"></a>

## §14.1.4 · Reliable FIFO channels · Which send caused this receive?

Use the queue invariant to pair sends and receives by position, including when two sends have identical payloads. Then follow the receive task to prove that every sent occurrence eventually reaches its matching position.

#### queue_balance

Received payloads followed by queued payloads equal the sent history. Induction follows the actual channel steps and uses an empty initial queue.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L53)

```lean
/-- Safety invariant: at every boundary of an initialized execution, the received
history followed by the in-flight queue equals the sent history. -/
theorem queue_balance {M : Type} {r : Path (List M) (Port × M)}
    (hexec : r.IsExecution (single M)) (n : Nat) :
    received r n ++ r.stateAt n = sent r n := by
  induction n with
  | zero =>
    have hinit : r.start = [] := hexec.1
    simp [received, sent, Path.stateAt, hinit]
  | succ n ih =>
    cases he : r.events.get? n with
    | none =>
      simp [received, sent, Path.stateAt, he, ih]
    | some e =>
      rcases e with ⟨⟨p, m⟩, q⟩
      have hstep := hexec.2 n (p, m) q he
      cases p with
      | send =>
        have hq := step_send hstep
        simp only [received, sent, Path.stateAt, he, hq]
        rw [← List.append_assoc, ih]
      | pass =>
        exact (step_pass hstep).elim
      | receive =>
        have hq := step_receive hstep
        simp only [received, sent, Path.stateAt, he]
        rw [List.append_assoc]
        change received r n ++ (m :: q) = sent r n
        rw [← hq, ih]
```

#### receive_has_earlier_send

The matching send has the same payload and ordinal position. The ordinal is counted before the corresponding event.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L332)

```lean
/-- A receive has an earlier send of the same value at the same ordinal
position. This requires only execution legality and the empty initial queue. -/
theorem receive_has_earlier_send {M : Type} {r : Path (List M) (Port × M)}
    (run : r.IsExecution (single M)) {t : Nat} {m : M} {q : List M}
    (event : r.events.get? t = some ((.receive, m), q)) :
    ∃ s < t, ∃ u, r.events.get? s = some ((.send, m), u) ∧
      (sent r s).length = (received r t).length := by
  have head := step_receive (run.2 t (.receive, m) q event)
  apply sent_occurrence t
  rw [← queue_balance run t, head, List.getElem?_append_right le_rfl]
  simp
```

#### send_rank_strict

A real send increases the send rank on all later boundaries.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L359)

```lean
/-- Two successive send occurrences have strictly increasing send ranks, even
when their message payloads are identical. -/
theorem send_rank_strict {M : Type} {r : Path (List M) (Port × M)}
    {s t : Nat} (before : s < t) {m : M} {q : List M}
    (event : r.events.get? s = some ((.send, m), q)) :
    (sent r s).length < (sent r t).length := by
  have rank := (history_lengths_mono r (show s + 1 ≤ t from before)).1
  simp [sent, event] at rank
  omega
```

#### receive_rank_strict

A real receive increases the receive rank on all later boundaries.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L369)

```lean
/-- Strict receive ranks exclude using one send occurrence for two deliveries. -/
theorem receive_rank_strict {M : Type} {r : Path (List M) (Port × M)}
    {s t : Nat} (before : s < t) {m : M} {q : List M}
    (event : r.events.get? s = some ((.receive, m), q)) :
    (received r s).length < (received r t).length := by
  have rank := (history_lengths_mono r (show s + 1 ≤ t from before)).2
  simp [received, event] at rank
  omega
```

#### receiveTask_enabled_iff

The receive task is enabled exactly when the queue has a head.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L95)

```lean
/-- The receive task is enabled at a queue state iff the queue is nonempty. -/
theorem receiveTask_enabled_iff {M : Type} [Nonempty M] (q : List M) :
    (receiveTask M).Enabled () q ↔ q ≠ [] := by
  constructor
  · rintro ⟨⟨p, m⟩, t, (rfl : p = .receive), step⟩ rfl
    have h : ([] : List M) = m :: t := step_receive step
    cases h
  · intro hne
    cases q with
    | nil => exact (hne rfl).elim
    | cons m t =>
      refine ⟨(.receive, m), t, rfl, ?_⟩
      simp [single, SerialFIFO.channel]
```

#### queued_eventually_received

Induct on the number of messages ahead of the occurrence. Fairness supplies the next receive, and sends can append only behind it.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L246)

```lean
/-- Every queued occurrence at index `k` of `r.stateAt n` is eventually received
at exact receive rank `(received r n).length + k`. -/
theorem queued_eventually_received {M : Type} [Nonempty M]
    {r : Path (List M) (Port × M)}
    (hlegal : r.Legal (single M))
    (hfair : r.Fair (receiveTask M))
    {n k : Nat} {m : M}
    (hpos : (r.stateAt n)[k]? = some m) :
    ∃ t q, n ≤ t ∧
      r.events.get? t = some ((.receive, m), q) ∧
      (received r t).length = (received r n).length + k := by
  have go : ∀ k n, (r.stateAt n)[k]? = some m →
      ∃ t q, n ≤ t ∧
        r.events.get? t = some ((.receive, m), q) ∧
        (received r t).length = (received r n).length + k := by
    intro k
    induction k with
    | zero =>
      intro n h0
      cases hqn : r.stateAt n with
      | nil => simp [hqn] at h0
      | cons x rest =>
        have hxm : x = m := by simpa [hqn] using h0
        subst x
        have hne : r.stateAt n ≠ [] := by simp [hqn]
        obtain ⟨t, m', q, extra, hnt, he, hrec, hstate⟩ :=
          exists_first_receive hlegal hfair hne
        have hstep : r.stateAt t = m' :: q := step_receive (hlegal t (.receive, m') q he)
        have hcons : m' = m ∧ q = rest ++ extra := by
          simpa [hqn] using hstep.symm.trans hstate
        obtain ⟨rfl, _⟩ := hcons
        exact ⟨t, q, hnt, he, by simp [hrec]⟩
    | succ k ih =>
      intro n hsk
      cases hqn : r.stateAt n with
      | nil => simp [hqn] at hsk
      | cons x rest =>
        have hrest : rest[k]? = some m := by simpa [hqn] using hsk
        have hne : r.stateAt n ≠ [] := by simp [hqn]
        obtain ⟨t₁, m₁, q₁, extra, hnt₁, he₁, hrec₁, hstate₁⟩ :=
          exists_first_receive hlegal hfair hne
        have hstep : r.stateAt t₁ = m₁ :: q₁ := step_receive (hlegal t₁ (.receive, m₁) q₁ he₁)
        have hcons : m₁ = x ∧ q₁ = rest ++ extra := by
          simpa [hqn] using hstep.symm.trans hstate₁
        have hstate_next : r.stateAt (t₁ + 1) = rest ++ extra := by
          simp [Path.stateAt, he₁, hcons.2]
        have hrec_next : received r (t₁ + 1) = received r n ++ [m₁] := by
          simp [received, he₁, hrec₁]
        have hpos_next : (r.stateAt (t₁ + 1))[k]? = some m := by
          rw [hstate_next]
          exact getElem?_append_of_some hrest
        obtain ⟨t, q, hle, he, hlen⟩ := ih (t₁ + 1) hpos_next
        refine ⟨t, q, by omega, he, ?_⟩
        rw [hlen, hrec_next, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
  exact go k n hpos
```

#### send_eventually_received

A send appends its own occurrence. Queue balance identifies the new position's receive rank with the send rank.

[Lean source](../DistributedAlgorithms/IOA/ReliableFIFO.lean#L378)

```lean
/-- Main reliable-FIFO delivery theorem: in any fair initialized execution, every
`send` event at `s` with payload `m` is eventually matched by a later `receive`
event at `t > s` with payload `m` whose receive rank equals `(sent r s).length`. -/
theorem send_eventually_received {M : Type} [Nonempty M]
    {r : Path (List M) (Port × M)}
    (hexec : r.IsExecution (single M))
    (hfair : r.Fair (receiveTask M))
    {s : Nat} {m : M} {q : List M}
    (hs : r.events.get? s = some ((.send, m), q)) :
    ∃ t q', t > s ∧
      r.events.get? t = some ((.receive, m), q') ∧
      (received r t).length = (sent r s).length := by
  have hq : q = r.stateAt s ++ [m] := step_send (hexec.2 s (.send, m) q hs)
  have hstate : r.stateAt (s + 1) = r.stateAt s ++ [m] := by
    simp [Path.stateAt, hs, hq]
  have hrec : received r (s + 1) = received r s := by
    simp [received, hs]
  have hpos : (r.stateAt (s + 1))[(r.stateAt s).length]? = some m := by
    rw [hstate]
    exact getElem?_append_singleton (r.stateAt s) m
  obtain ⟨t, q', hle, he, hlen⟩ := queued_eventually_received hexec.2 hfair hpos
  have hbal : (received r s).length + (r.stateAt s).length = (sent r s).length := by
    have h := congrArg List.length (queue_balance hexec s)
    simpa [List.length_append] using h
  refine ⟨t, q', by omega, he, ?_⟩
  rw [hlen, hrec, hbal]
```

<a id="fifo-fairness-delay"></a>

## §14.1.5 · Communication and elapsed time · Does fair delivery give a deadline?

Send a finite batch before draining the queue. The run is fair even when the first message has to wait through an arbitrarily large number of send events.

#### delayed

Enqueue the same payload at each of the first c events, then remove its copies one at a time.

[Lean source](../DistributedAlgorithms/IOA/FIFODelay.lean#L10)

```lean
/-- Send copies of one message before draining the queue at the same rate. -/
def delayed (copies : Nat) : Path (List Message) (Port × Message) where
  start := []
  events :=
    { get? := fun i =>
        if i < copies then some ((send, one), List.replicate (i + 1) one)
        else if i < 2 * copies then some ((receive, one), List.replicate (2 * copies - (i + 1)) one)
        else none
      noHoles := by
        intro i j lt present
        by_cases hi : i < copies
        · simp [hi]
        by_cases hj : j < 2 * copies
        · simp [hi, show i < 2 * copies by omega]
        · have hnc : ¬ j < copies := by omega
          simp [hj, hnc] at present }
```

#### delayed_stateAt

At boundary i the queue contains min(i, 2c − i) copies, with subtraction truncated at zero.

[Lean source](../DistributedAlgorithms/IOA/FIFODelay.lean#L27)

```lean
theorem delayed_stateAt (copies i : Nat) :
    (delayed copies).stateAt i = List.replicate (min i (2 * copies - i)) one := by
  induction i with
  | zero => simp [Path.stateAt, delayed]
  | succ i ih =>
    simp only [Path.stateAt, delayed]
    by_cases beforeDrain : i < copies
    · simp [beforeDrain, Nat.min_eq_left (show i + 1 ≤ 2 * copies - (i + 1) by omega)]
    · by_cases draining : i < 2 * copies
      · simp [beforeDrain, draining,
          Nat.min_eq_right (show 2 * copies - (i + 1) ≤ i + 1 by omega)]
      · simp [beforeDrain, draining, show 2 * copies - (i + 1) = 0 by omega]
        change (delayed copies).stateAt i = []
        simpa [show 2 * copies - i = 0 by omega] using ih
```

#### delayed_execution

The increasing part appends a message. The decreasing part removes the current head. At the end the execution has no further events.

[Lean source](../DistributedAlgorithms/IOA/FIFODelay.lean#L42)

```lean
theorem delayed_execution (copies : Nat) : (delayed copies).IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro i a q hit
  rw [delayed_stateAt]
  by_cases beforeDrain : i < copies
  · simp only [delayed, beforeDrain, ite_true, Option.some.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have hm : min i (2 * copies - i) = i := Nat.min_eq_left (by omega)
    simp [SerialFIFO.single, SerialFIFO.channel, hm, List.replicate_succ']
  · by_cases draining : i < 2 * copies
    · simp only [delayed, beforeDrain, ite_false, draining, ite_true, Option.some.injEq] at hit
      rcases hit with ⟨rfl, rfl⟩
      have hm : min i (2 * copies - i) = 2 * copies - i := Nat.min_eq_right (by omega)
      rw [hm, show 2 * copies - i = (2 * copies - (i + 1)) + 1 by omega]
      simp [SerialFIFO.single, SerialFIFO.channel, List.replicate_succ]
    · simp [delayed, beforeDrain, draining] at hit
```

#### delayed_fair

After the drain, the queue stays empty and the receive task stays disabled.

[Lean source](../DistributedAlgorithms/IOA/FIFODelay.lean#L59)

```lean
theorem delayed_fair (copies : Nat) : (delayed copies).Fair receiveTask := by
  intro ()
  right
  intro n
  refine ⟨max n (2 * copies), Nat.le_max_left .., ?_⟩
  intro enabled
  apply (enabled_iff _).1 enabled
  rw [delayed_stateAt]
  simp [show 2 * copies - max n (2 * copies) = 0 by omega]
```

#### fair_delay_unbounded

For every proposed bound, there is a fair execution whose first send is at index zero and whose first receive is strictly beyond the bound.

[Lean source](../DistributedAlgorithms/IOA/FIFODelay.lean#L69)

```lean
/-- Fairness supplies eventual delivery with no uniform bound in event counts. -/
theorem fair_delay_unbounded (steps : Nat) :
    ∃ r : Path (List Message) (Port × Message), r.IsFairExecution receiveTask ∧
      r.events.get? 0 = some ((send, one), [one]) ∧
      ∀ j ≤ steps, ¬ r.TaskOccurs receiveTask () j := by
  let r := delayed (steps + 1)
  refine ⟨r, ⟨delayed_execution _, delayed_fair _⟩, ?_, ?_⟩
  · simp [r, delayed]
  · intro j before
    rintro ⟨a, q, event, member⟩
    have lt : j < steps + 1 := by omega
    simp only [r, delayed, lt, ite_true, Option.some.injEq] at event
    obtain ⟨rfl, rfl⟩ := event
    cases (show send = receive from member)
```

<a id="broadcast-pairwise-order"></a>

## §14.2 · Broadcast · Can two receivers see opposite broadcast orders?

One send reaches a queue for every receiver, but distinct queues can drain in different interleavings. Inspect a fair execution and its two receiver views.

#### broadcast_delivered

Set the recipients to the whole finite population, then apply the per-recipient multicast theorem.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L408)

```lean
/-- Broadcast is a multicast to the complete finite population, including the
sender. The guarantee is unconditional over the choice of recipient. -/
theorem broadcast_delivered [Fintype Node] (r : Path (NetworkState State M) Label)
    (run : r.IsFairExecution (tasks P processTasks)) {i : Nat} {src : Node} {m : M} {s}
    (event : r.events.get? i = some (broadcast src m, s)) (dst : Node) :
    ∃! j, i < j ∧ (∃ t, r.events.get? j = some (.receive src dst m, t)) ∧
      deliveryRank r src dst j = submitRank r src dst i :=
  multicast_delivered P processTasks r run event (Finset.mem_univ dst)
```

#### reversedOrders_execution

Two nodes each broadcast once, creating four pending deliveries. Each receiver sees its own sender first.

[Lean source](../DistributedAlgorithms/IOA/MulticastExamples.lean#L51)

```lean
theorem reversedOrders_execution : reversedOrders.IsExecution (network endpoints) := by
  refine ⟨?_, ?_⟩
  · intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> rfl
    · cases src <;> cases dst <;> rfl
  intro n a t hit
  rcases n with _ | _ | _ | _ | _ | _ | n
  · cases hit
    refine ⟨present (c := .inl false) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.send, false), rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inl true) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.send, true), rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (false,false)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, false), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (true,true)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, true), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (true,false)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, true), rfl, rfl, rfl⟩ | rfl
  · cases hit
    refine ⟨present (c := .inr (false,true)) (by decide), ?_⟩
    intro c
    rcases c with i | ⟨src,dst⟩
    · cases i <;> simp [Participates, family, endpoints, endpoint, role, control, listener,
        broadcast, reversedOrders, Path.stateAt, Path.ofList, Word.ofList, config]
      all_goals rfl
    · cases src <;> cases dst
      all_goals first | exact ⟨(.receive, false), rfl, rfl, rfl⟩ | rfl
  · cases hit
```

#### reversedOrders_fair

Both endpoint tasks and all four delivery tasks are disabled in the final state.

[Lean source](../DistributedAlgorithms/IOA/MulticastExamples.lean#L131)

```lean
theorem reversedOrders_fair : reversedOrders.IsFairExecution (tasks endpoints processTasks) := by
  refine ⟨reversedOrders_execution, ?_⟩
  apply (reversedOrders.fair_iff_of_finite (tasks endpoints processTasks) rfl).2
  rintro ⟨c,k⟩ enabled
  have localEnabled := (family_task_enabled_iff (compatible endpoints)
    (localTasks endpoints processTasks) _ c k).1 enabled
  rcases c with i | ⟨src,dst⟩
  · change Unit at k
    cases k
    exact sent_no_control i (by cases i <;> exact localEnabled)
  · change Unit at k
    cases k
    rcases localEnabled with ⟨a,t,⟨m,h⟩,⟨p,h',step⟩⟩
    rw [h] at h'
    cases Option.some.inj h'
    have empty : ([] : List Bool) = m :: t := by
      have := ReliableFIFO.step_receive step
      cases src <;> cases dst <;> exact this
    cases empty
```

#### different_cross_source_orders

Node false receives first from false, and node true first from true. Each source–destination pair still satisfies FIFO.

[Lean source](../DistributedAlgorithms/IOA/MulticastExamples.lean#L156)

```lean
theorem different_cross_source_orders :
    reversedOrders.IsFairExecution (tasks endpoints processTasks) ∧
      deliveryOrder false = [false,true] ∧ deliveryOrder true = [true,false] :=
  ⟨reversedOrders_fair, rfl, rfl⟩
```

<a id="multicast-occurrence"></a>

## §14.3 · Multicast · Which receivers owe a delivery for a multicast?

Inspect the addressed queues, trace each receive to its unique send occurrence, and check why one submission can have several deliveries.

#### compatible

A submission has one controlling process and a finite set of listening links. Each receive is controlled by one link and accepted at the addressed endpoint.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L183)

```lean
/-- Every label has at most one controller and finitely many listeners (at most one
endpoint, or the target links of a finite destination set), even when `Node` is
infinite. Thus each label has finite participation. -/
theorem compatible (P : Endpoints State M Input Output Local) : FamilyCompatible (family P) where
  pairwise c d ne a := by
    rw [family_role, family_role]
    refine ⟨?_, other_absent ne, other_absent (Ne.symm ne)⟩
    intro hc hd
    rw [output_iff] at hc hd
    exact ne (congrArg Prod.fst (Option.some.inj (hc.symm.trans hd)))
  finite_participation a := by
    rcases participants_iff a with ⟨L, hL⟩
    refine ⟨L, ?_⟩
    intro c
    rw [family_role]
    have hc := hL c
    grind
```

#### submission_queue_step

A single submission appends to each addressed queue for that source. Every other queue is unchanged.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L250)

```lean
/-- Each addressed FIFO gains exactly one copy, and every other FIFO
remains unchanged, in the same global step. -/
theorem submission_queue_step {s t : NetworkState State M} {src : Node} {edge : Node × Node}
    {targets : Finset Node} {m : M}
    (step : (network P).step s (.send src targets m) t) :
    linkQueue t edge =
      if src = edge.1 ∧ edge.2 ∈ targets then linkQueue s edge ++ [m]
      else linkQueue s edge := by
  have component := step.2 (.inr edge)
  by_cases addressed : src = edge.1 ∧ edge.2 ∈ targets
  · simpa [Participates, family, fifo, LabeledFIFO.channel, port, addressed,
      SerialFIFO.single, SerialFIFO.channel] using component
  · simpa [Participates, family, fifo, LabeledFIFO.channel, port, addressed, LocalState] using component
```

#### projected_receive_cause

Use the preserved local index of each selected event to recover the original send and its global position.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFOProjection.lean#L46)

```lean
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
```

#### receipt_has_submission

The matching send is earlier, names this receiver, and has the same payload and ordinal. The ordinal makes the cause unique.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L320)

```lean
/-- Receipt has a unique earlier same-rank submission addressed to this receiver. -/
theorem receipt_has_submission (r : Path (NetworkState State M) Label)
    (run : r.IsExecution (network P)) {i : Nat} {src dst : Node} {m : M} {s}
    (event : r.events.get? i = some (.receive src dst m, s)) :
    ∃! j, j < i ∧ (∃ targets t, r.events.get? j = some (.send src targets m, t) ∧ dst ∈ targets) ∧
      submitRank r src dst j = deliveryRank r src dst i := by
  have exec := family_execution_projection (compatible P) r run (.inr (src,dst))
  obtain ⟨j, before, a, t, hit, decoded, rank⟩ :=
    LabeledFIFO.projected_receive_cause exec event (input_port src dst m)
  obtain ⟨targets, rfl, member⟩ := decode_submit decoded
  refine ⟨j, ⟨before, ⟨targets, t, hit, member⟩, rank⟩, ?_⟩
  rintro k ⟨_, ⟨other, u, otherHit, otherMember⟩, otherRank⟩
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · have strict := LabeledFIFO.projected_send_rank_strict exec lt otherHit
      (show port (src,dst) (.send src other m : Label) = some (.send, m) by simp [port, otherMember])
    change submitRank r src dst k < submitRank r src dst j at strict
    change submitRank r src dst j = deliveryRank r src dst i at rank
    omega
  · exact eq
  · have strict := LabeledFIFO.projected_send_rank_strict exec gt hit decoded
    change submitRank r src dst j < submitRank r src dst k at strict
    change submitRank r src dst j = deliveryRank r src dst i at rank
    omega
```

#### projected_send_delivery

A later receive in the decoded link path has a later source index in the global execution.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFOProjection.lean#L65)

```lean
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
```

#### multicast_delivered

Weak task fairness gives a later receive with the send's ordinal on every selected source–destination link.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L379)

```lean
/-- Every addressed node has exactly one matching receive occurrence in a fair
execution. Fairness is per sender–receiver delivery task. -/
theorem multicast_delivered (r : Path (NetworkState State M) Label)
    (run : r.IsFairExecution (tasks P processTasks)) {i : Nat} {src dst : Node}
    {targets : Finset Node} {m : M} {s}
    (event : r.events.get? i = some (.send src targets m, s)) (member : dst ∈ targets) :
    ∃! j, i < j ∧ (∃ t, r.events.get? j = some (.receive src dst m, t)) ∧
      deliveryRank r src dst j = submitRank r src dst i := by
  have fair := family_fair_execution_projection (compatible P) (localTasks P processTasks)
    r run (.inr (src,dst))
  have send : port (src,dst) (.send src targets m : Label) = some (.send, m) := by simp [port, member]
  obtain ⟨j, after, a, t, hit, decoded, rank⟩ :=
    LabeledFIFO.projected_send_delivery (receiveLabel := .receive src dst)
      (decodesReceive := input_port src dst) fair event send
  have eq := decode_delivery decoded
  subst a
  refine ⟨j, ⟨after, ⟨t, hit⟩, rank⟩, ?_⟩
  rintro k ⟨_, ⟨u, otherHit⟩, otherRank⟩
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · have strict := LabeledFIFO.projected_receive_rank_strict fair.1 lt otherHit (input_port src dst m)
    change deliveryRank r src dst k < deliveryRank r src dst j at strict
    change deliveryRank r src dst j = submitRank r src dst i at rank
    omega
  · exact eq
  · have strict := LabeledFIFO.projected_receive_rank_strict fair.1 gt hit decoded
    change deliveryRank r src dst j < deliveryRank r src dst k at strict
    change deliveryRank r src dst j = submitRank r src dst i at rank
    omega
```

#### per_pair_fifo

The ordinals of two matching receptions force the same order as their submissions for a fixed sender and receiver.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L344)

```lean
/-- The observed receive order agrees with the submission order for two
occurrences with the same source and destination. -/
theorem per_pair_fifo (r : Path (NetworkState State M) Label)
    (run : r.IsExecution (network P)) {i₁ i₂ j₁ j₂ : Nat} {src dst : Node}
    {a₁ b₂} {targets : Finset Node} {m₁ m₂ : M}
    (before : i₁ < i₂) (send₁ : r.events.get? i₁ = some (.send src targets m₁, a₁))
    (member : dst ∈ targets)
    (recv₂ : r.events.get? j₂ = some (.receive src dst m₂, b₂))
    (rank₁ : submitRank r src dst i₁ = deliveryRank r src dst j₁)
    (rank₂ : submitRank r src dst i₂ = deliveryRank r src dst j₂) :
    j₁ < j₂ := by
  have exec := family_execution_projection (compatible P) r run (.inr (src,dst))
  have strict := LabeledFIFO.projected_send_rank_strict exec before send₁
    (show port (src,dst) (.send src targets m₁ : Label) = some (.send, m₁) by simp [port, member])
  change submitRank r src dst i₁ < submitRank r src dst i₂ at strict
  rcases Nat.lt_trichotomy j₁ j₂ with lt | eq | gt
  · exact lt
  · subst j₂
    omega
  · have wrong := LabeledFIFO.projected_receive_rank_strict exec gt recv₂ (input_port src dst m₂)
    change deliveryRank r src dst j₂ < deliveryRank r src dst j₁ at wrong
    omega
```

#### submission_count_step

A submission counts once regardless of how many queues it updates.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L242)

```lean
/-- One submission is one communication event regardless of recipient count. -/
theorem submission_count_step {W : Type} {r : Path W Label} {i : Nat} {src : Node}
    {targets : Finset Node} {m : M} {t : W}
    (event : r.events.get? i = some (.send src targets m, t)) :
    r.events.count (fun e => match e.1 with | .send .. => some () | _ => none) (i+1) =
      r.events.count (fun e => match e.1 with | .send .. => some () | _ => none) i + 1 := by
  simp [Word.count_succ, event]
```

#### submission_fanout

For a finite population, the number of queues whose lengths change in that step, counted over all sender–receiver pairs, equals the size of the recipient set.

[Lean source](../DistributedAlgorithms/IOA/Multicast.lean#L264)

```lean
/-- For finite populations, count the changed queues over all ordered pairs,
including pairs whose source did not submit the message. -/
theorem submission_fanout [Fintype Node] {s t : NetworkState State M} {src : Node}
    {targets : Finset Node} {m : M}
    (step : (network P).step s (.send src targets m) t) :
    (Finset.univ.filter (fun edge : Node × Node =>
      (linkQueue t edge).length ≠
        (linkQueue s edge).length)).card = targets.card := by
  let outgoing : Node ↪ Node × Node := ⟨fun dst => (src, dst), fun _ _ eq => congrArg Prod.snd eq⟩
  suffices eq : (Finset.univ.filter (fun edge : Node × Node =>
      (linkQueue t edge).length ≠
        (linkQueue s edge).length)) = targets.map outgoing by
    rw [eq, Finset.card_map]
  ext edge
  rw [Finset.mem_filter, Finset.mem_map, submission_queue_step P (edge := edge) step]
  have addressed : (∃ dst ∈ targets, outgoing dst = edge) ↔ src = edge.1 ∧ edge.2 ∈ targets := by
    constructor
    · rintro ⟨dst, member, rfl⟩
      exact ⟨rfl, member⟩
    · rintro ⟨source, member⟩
      exact ⟨edge.2, member, Prod.ext source rfl⟩
  rw [addressed]
  by_cases member : src = edge.1 ∧ edge.2 ∈ targets
  · let before : List M := s (.inr edge)
    simp only [Finset.mem_univ, true_and, member, iff_true]
    change (before ++ [m]).length ≠ before.length
    simp
  · simp [member]
```

## Supporting definitions and lemmas

#### projected_receive_rank_strict

When two global events are ordered, the earlier retained receive increases its link ordinal before the later event.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFOProjection.lean#L98)

```lean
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
```

#### projected_send_rank_strict

When two global events are ordered, the earlier retained send increases its link ordinal before the later event.

[Lean source](../DistributedAlgorithms/IOA/LabeledFIFOProjection.lean#L88)

```lean
/-- Distinct submissions on a link have strictly increasing ranks. -/
theorem projected_send_rank_strict (exec : (r.project (channel decode) coord).IsExecution (channel decode))
    {i j : Nat} {a : Act} {s : W} {m : M}
    (lt : i < j) (hit : r.events.get? i = some (a, s)) (send : decode a = some (.send, m)) :
    (submitted r decode coord i).length < (submitted r decode coord j).length := by
  have sig := present_send send
  have event := (r.project_event_iff (channel decode) coord _ _ _).2 ⟨i, s, hit, sig, rfl, rfl⟩
  have decoded := (decode_event_iff exec.2).2 ⟨a, event, send⟩
  exact ReliableFIFO.send_rank_strict (retained_strict (r := r) lt hit sig) decoded
```
