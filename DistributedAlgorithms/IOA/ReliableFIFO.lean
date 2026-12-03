import DistributedAlgorithms.IOA.SerialFIFO
import DistributedAlgorithms.IOA.FairProjection

/-! Point-to-point reliable FIFO channel properties on `SerialFIFO.single M`.
Lynch, *Distributed Algorithms*, §14.1. -/

namespace DistributedAlgorithms.IOA.ReliableFIFO

open SerialFIFO

/-- Payloads sent strictly before boundary `n`. -/
def sent {M : Type} (r : Path (List M) (Port × M)) : Nat → List M
  | 0 => []
  | n + 1 =>
    match r.events.get? n with
    | none => sent r n
    | some ((p, m), _) =>
      match p with
      | .send => sent r n ++ [m]
      | .pass => sent r n
      | .receive => sent r n

/-- Payloads received strictly before boundary `n`. -/
def received {M : Type} (r : Path (List M) (Port × M)) : Nat → List M
  | 0 => []
  | n + 1 =>
    match r.events.get? n with
    | none => received r n
    | some ((p, m), _) =>
      match p with
      | .send => received r n
      | .pass => received r n
      | .receive => received r n ++ [m]

/-- A `send` step appends the payload to the back of the queue. -/
theorem step_send {M : Type} {q t : List M} {m : M}
    (h : (single M).step q (.send, m) t) :
    t = q ++ [m] := by
  simpa [single, SerialFIFO.channel] using h

/-- A `receive` step removes the payload from the head of the queue. -/
theorem step_receive {M : Type} {q t : List M} {m : M}
    (h : (single M).step q (.receive, m) t) :
    q = m :: t := by
  simpa [single, SerialFIFO.channel] using h

/-- The `pass` port is absent in `SerialFIFO.single M` and has no steps. -/
theorem step_pass {M : Type} {q t : List M} {m : M}
    (h : (single M).step q (.pass, m) t) :
    False := by
  simp [single, SerialFIFO.channel] at h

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

/-- The single locally controlled task contains every `receive` action. -/
def receiveTask (M : Type) [hM : Nonempty M] : TaskPartition (single M) where
  Task := Unit
  member _ a := a.1 = .receive
  nonempty _ := by
    obtain ⟨m⟩ := hM
    exact ⟨(.receive, m), rfl⟩
  covers := by
    rintro ⟨p, _⟩
    cases p <;> simp [LocallyControlled, single, SerialFIFO.channel]
  disjoint := fun _ _ => Subsingleton.elim _ _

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

private theorem getElem?_append_of_some {α : Type} {xs ys : List α} {k : Nat} {m : α}
    (h : xs[k]? = some m) : (xs ++ ys)[k]? = some m := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      simp at h
      simpa using ih h

private theorem getElem?_append_singleton {α : Type} (xs : List α) (m : α) :
    (xs ++ [m])[xs.length]? = some m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp

private theorem exists_least_ge {P : Nat → Prop} {n : Nat}
    (h : ∃ t, n ≤ t ∧ P t) :
    ∃ t, n ≤ t ∧ P t ∧ ∀ j, n ≤ j → j < t → ¬ P j := by
  have aux : ∀ bound d, d ≤ bound → P (n + d) →
      ∃ k, P (n + k) ∧ ∀ i, i < k → ¬ P (n + i) := by
    intro bound
    induction bound with
    | zero =>
      intro d hd hp
      have h0 : d = 0 := by omega
      subst h0
      exact ⟨0, hp, fun _ hi => by omega⟩
    | succ b ih =>
      intro d hd hp
      by_cases hex : ∃ i, i ≤ b ∧ P (n + i)
      · obtain ⟨i, hib, hpi⟩ := hex
        exact ih i hib hpi
      · refine ⟨d, hp, fun i hi hpi => hex ⟨i, by omega, hpi⟩⟩
  obtain ⟨t, hle, ht⟩ := h
  have htn : n + (t - n) = t := by omega
  obtain ⟨k, hk, hmin⟩ := aux (t - n) (t - n) (Nat.le_refl _) (by rw [htn]; exact ht)
  refine ⟨n + k, by omega, hk, fun j hnj hjk hpj => ?_⟩
  have hjn : n + (j - n) = j := by omega
  exact hmin (j - n) (by omega) (by rw [hjn]; exact hpj)

/-- If no `receive` occurs in `[n, t)`, the receive history is unchanged and
the queue at `n` remains a prefix of the queue at `t` (even past the end of a
finite path). -/
private theorem no_receive_preserves {M : Type} {r : Path (List M) (Port × M)}
    (hlegal : r.Legal (single M)) {n t : Nat} (hle : n ≤ t)
    (hno : ∀ j, n ≤ j → j < t → ∀ m q, r.events.get? j ≠ some ((.receive, m), q)) :
    received r t = received r n ∧ ∃ extra, r.stateAt t = r.stateAt n ++ extra := by
  have aux : ∀ d,
      (∀ j, n ≤ j → j < n + d → ∀ m q, r.events.get? j ≠ some ((.receive, m), q)) →
      received r (n + d) = received r n ∧ ∃ extra, r.stateAt (n + d) = r.stateAt n ++ extra := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨rfl, [], by simp⟩
    | succ d ih =>
      intro hnod
      have hprev : ∀ j, n ≤ j → j < n + d → ∀ m q, r.events.get? j ≠ some ((.receive, m), q) :=
        fun j hnj hjd => hnod j hnj (by omega)
      obtain ⟨hrec, extra, hstate⟩ := ih hprev
      change received r ((n + d) + 1) = received r n ∧
        ∃ extra', r.stateAt ((n + d) + 1) = r.stateAt n ++ extra'
      cases he : r.events.get? (n + d) with
      | none =>
        refine ⟨?_, extra, ?_⟩
        · simp [received, he, hrec]
        · simp [Path.stateAt, he, hstate]
      | some e =>
        rcases e with ⟨⟨p, m⟩, q⟩
        have hstep := hlegal (n + d) (p, m) q he
        cases p with
        | send =>
          have hq := step_send hstep
          refine ⟨?_, extra ++ [m], ?_⟩
          · simp [received, he, hrec]
          · simp only [Path.stateAt, he, hq, hstate, List.append_assoc]
        | pass =>
          exact (step_pass hstep).elim
        | receive =>
          exact (hnod (n + d) (by omega) (by omega) m q he).elim
  have htn : n + (t - n) = t := by omega
  rw [← htn]
  exact aux (t - n) (fun j hnj hjt => hno j hnj (by omega))

/-- Under fairness, a nonempty queue at boundary `n` eventually sees a `receive`. -/
private theorem exists_receive_ge {M : Type} [Nonempty M]
    {r : Path (List M) (Port × M)}
    (hlegal : r.Legal (single M))
    (hfair : r.Fair (receiveTask M))
    {n : Nat} (hne : r.stateAt n ≠ []) :
    ∃ t, n ≤ t ∧ ∃ m q, r.events.get? t = some ((.receive, m), q) := by
  rcases hfair () with hoften | hdis
  · obtain ⟨t, hnt, a, q, he, hmem⟩ := hoften n
    rcases a with ⟨p, m⟩
    have hp : p = .receive := hmem
    subst hp
    exact ⟨t, hnt, m, q, he⟩
  · obtain ⟨u, hnu, hoff⟩ := hdis n
    have hempty : r.stateAt u = [] := by
      by_cases h : r.stateAt u = []
      · exact h
      · exact (hoff ((receiveTask_enabled_iff (r.stateAt u)).2 h)).elim
    by_cases hrec : ∃ j, n ≤ j ∧ j < u ∧ ∃ m q, r.events.get? j = some ((.receive, m), q)
    · obtain ⟨j, hnj, _, hmq⟩ := hrec
      exact ⟨j, hnj, hmq⟩
    · have hno : ∀ j, n ≤ j → j < u → ∀ m q, r.events.get? j ≠ some ((.receive, m), q) := by
        intro j hnj hju m q he
        exact hrec ⟨j, hnj, hju, m, q, he⟩
      obtain ⟨_, extra, hstate⟩ := no_receive_preserves hlegal hnu hno
      rw [hempty] at hstate
      have hnil : r.stateAt n = [] := by
        cases hq : r.stateAt n with
        | nil => rfl
        | cons _ _ => simp [hq] at hstate
      exact (hne hnil).elim

/-- Under fairness, a nonempty queue at boundary `n` has a first `receive` at or
after `n`, at which point the receive history is unchanged and the queue at `n`
is a prefix of the queue at that receive. -/
theorem exists_first_receive {M : Type} [Nonempty M]
    {r : Path (List M) (Port × M)}
    (hlegal : r.Legal (single M))
    (hfair : r.Fair (receiveTask M))
    {n : Nat} (hne : r.stateAt n ≠ []) :
    ∃ t m q extra, n ≤ t ∧
      r.events.get? t = some ((.receive, m), q) ∧
      received r t = received r n ∧
      r.stateAt t = r.stateAt n ++ extra := by
  obtain ⟨t, hnt, ⟨m, q, he⟩, hmin⟩ := exists_least_ge (exists_receive_ge hlegal hfair hne)
  have hno : ∀ j, n ≤ j → j < t → ∀ m' q', r.events.get? j ≠ some ((.receive, m'), q') := by
    intro j hnj hjt m' q' hj
    exact hmin j hnj hjt ⟨m', q', hj⟩
  obtain ⟨hrec, extra, hstate⟩ := no_receive_preserves hlegal hnt hno
  exact ⟨t, m, q, extra, hnt, he, hrec, hstate⟩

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

private theorem sent_occurrence {M : Type} {r : Path (List M) (Port × M)}
    {k : Nat} {m : M} (n : Nat) (hit : (sent r n)[k]? = some m) :
    ∃ s < n, ∃ q, r.events.get? s = some ((.send, m), q) ∧ (sent r s).length = k := by
  induction n with
  | zero => simp [sent] at hit
  | succ n ih =>
    have earlier (h : (sent r n)[k]? = some m) :
        ∃ s < n + 1, ∃ q, r.events.get? s = some ((.send, m), q) ∧ (sent r s).length = k := by
      obtain ⟨s, lt, q, event, rank⟩ := ih h
      exact ⟨s, Nat.lt_succ_of_lt lt, q, event, rank⟩
    cases event : r.events.get? n with
    | none => exact earlier (by simpa [sent, event] using hit)
    | some pair =>
      rcases pair with ⟨⟨port, value⟩, q⟩
      cases port with
      | receive => exact earlier (by simpa [sent, event] using hit)
      | pass => exact earlier (by simpa [sent, event] using hit)
      | send =>
        simp only [sent, event] at hit
        by_cases old : k < (sent r n).length
        · rw [List.getElem?_append_left old] at hit
          exact earlier hit
        · rw [List.getElem?_append_right (by omega)] at hit
          have bound := (List.getElem?_eq_some_iff.mp hit).1
          have rank : (sent r n).length = k := by simp at bound; omega
          have same : value = m := by simpa [rank] using hit
          exact ⟨n, Nat.lt_succ_self n, q, same ▸ event, rank⟩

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

private theorem history_lengths_mono {M : Type} (r : Path (List M) (Port × M))
    {s t : Nat} (le : s ≤ t) :
    (sent r s).length ≤ (sent r t).length ∧ (received r s).length ≤ (received r t).length := by
  induction le with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step k _ ih =>
    have next : (sent r k).length ≤ (sent r (k+1)).length ∧
        (received r k).length ≤ (received r (k+1)).length := by
      cases event : r.events.get? k with
      | none => simp [sent, received, event]
      | some pair =>
        rcases pair with ⟨⟨port, _⟩, _⟩
        cases port <;> simp [sent, received, event]
    exact ⟨ih.1.trans next.1, ih.2.trans next.2⟩

/-- Two successive send occurrences have strictly increasing send ranks, even
when their message payloads are identical. -/
theorem send_rank_strict {M : Type} {r : Path (List M) (Port × M)}
    {s t : Nat} (before : s < t) {m : M} {q : List M}
    (event : r.events.get? s = some ((.send, m), q)) :
    (sent r s).length < (sent r t).length := by
  have rank := (history_lengths_mono r (show s + 1 ≤ t from before)).1
  simp [sent, event] at rank
  omega

/-- Strict receive ranks exclude using one send occurrence for two deliveries. -/
theorem receive_rank_strict {M : Type} {r : Path (List M) (Port × M)}
    {s t : Nat} (before : s < t) {m : M} {q : List M}
    (event : r.events.get? s = some ((.receive, m), q)) :
    (received r s).length < (received r t).length := by
  have rank := (history_lengths_mono r (show s + 1 ≤ t from before)).2
  simp [received, event] at rank
  omega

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

end DistributedAlgorithms.IOA.ReliableFIFO
