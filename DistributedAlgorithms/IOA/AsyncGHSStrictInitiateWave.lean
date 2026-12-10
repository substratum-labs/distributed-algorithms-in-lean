import DistributedAlgorithms.IOA.AsyncGHSTrafficView
import DistributedAlgorithms.IOA.AsyncGHSCoreState

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Extract the advertised level of an `Initiate` packet, ignoring all other packets. -/
def initiateLevel? : Packet → Option Nat
  | .initiate l _ _ => some l
  | _ => none

/-- Every pending `Initiate` on port `e` (in receiver inbox, physical FIFO, or
sender outbox) advertises a level strictly above the receiver's current level. -/
def StrictInitiatePending (G : Links Node Port) (c : Config Node Port) : Prop :=
  ∀ e l f mode, Packet.initiate l f mode ∈ pendingOn G c e →
    (c (.inl (G.target e))).level < l

/-- Along every directed port `e`, the advertised levels of pending `Initiate`
packets are strictly increasing in FIFO order (oldest first). -/
def StrictlyIncreasingInitiateWire (G : Links Node Port) (c : Config Node Port) : Prop :=
  ∀ e, ((pendingOn G c e).filterMap initiateLevel?).Pairwise (· < ·)

/-- No process simultaneously has pending `Initiate` packets arriving on two
distinct incoming ports. -/
def UniqueIncomingInitiatePort (G : Links Node Port) (c : Config Node Port) : Prop :=
  ∀ e1 e2 l1 f1 m1 l2 f2 m2,
    G.target e1 = G.target e2 →
    Packet.initiate l1 f1 m1 ∈ pendingOn G c e1 →
    Packet.initiate l2 f2 m2 ∈ pendingOn G c e2 →
    e1 = e2

/-- The three-part strict `Initiate`-wave invariant on a global configuration. -/
structure StrictInitiateWave (G : Links Node Port) (c : Config Node Port) : Prop where
  strictPending : StrictInitiatePending G c
  increasingWire : StrictlyIncreasingInitiateWire G c
  uniqueIncoming : UniqueIncomingInitiatePort G c

/-- At initialization (`k = 0`), every inbox, physical FIFO, and outbox is
empty, so `StrictInitiateWave` holds vacuously. -/
theorem strict_initiate_wave_initial (run : r.IsExecution (network G)) :
    StrictInitiateWave G (r.stateAt 0) := by
  have hEmpty : ∀ e, pendingOn G (r.stateAt 0) e = [] := by
    intro e
    have hTgt : r.start (.inl (G.target e)) = initial := run.1 (.inl (G.target e))
    have hSrc : r.start (.inl (G.source e)) = initial := run.1 (.inl (G.source e))
    have hWire : r.start (.inr e) = [] := run.1 (.inr e)
    simp [pendingOn, portPayloads, wirePackets, Path.stateAt, hTgt, hSrc, hWire, initial]
  refine ⟨?_, ?_, ?_⟩
  · intro e l f mode hMem; rw [hEmpty e] at hMem; cases hMem
  · intro e; rw [hEmpty e]; exact List.Pairwise.nil
  · intro e1 _ _ _ _ _ _ _ _ hMem _; rw [hEmpty e1] at hMem; cases hMem

/-- Every non-internal transition (`send`, `receive`, `invoke`, `stop`; `respond`
is empty) preserves `StrictInitiateWave` from any pre-state satisfying the
`SleepingCore` and coreless-level (`core = none → level = 0`) invariants. -/
theorem strict_initiate_wave_non_internal_preserved
    {s t : Config Node Port} {a : Action Node Port}
    (hSleep : ∀ i, SleepingCore (s (.inl i)))
    (hZero : ∀ i, (s (.inl i)).core = none → (s (.inl i)).level = 0)
    (step : (network G).step s a t)
    (hNotInt : ∀ i u, a ≠ .internal i u)
    (hWave : StrictInitiateWave G s) :
    StrictInitiateWave G t := by
  have hLevPres : ∀ i, (t (.inl i)).level = (s (.inl i)).level := by
    intro i
    have hPart : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at hPart
    split at hPart
    · rw [← hPart]
    · have hMove : localStep G i (s (.inl i)) a (t (.inl i)) := hPart
      rcases local_level_cases hMove (hSleep i) (hZero i) with hEq | ⟨_, _, _, _, hActInt, _⟩
      · exact hEq
      · exact (hNotInt i () hActInt).elim
  cases a with
  | internal j u => exact (hNotInt j u rfl).elim
  | send e m =>
    have hPend : ∀ p, pendingOn G t p = pendingOn G s p := fun p => send_preserves_pending G step p
    refine ⟨?_, ?_, ?_⟩
    · intro p l f mode hMem
      rw [hLevPres]
      rw [hPend p] at hMem
      exact hWave.strictPending p l f mode hMem
    · intro p; rw [hPend p]; exact hWave.increasingWire p
    · intro e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
      rw [hPend e1] at h1; rw [hPend e2] at h2
      exact hWave.uniqueIncoming e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
  | receive e m =>
    have hPend : ∀ p, pendingOn G t p = pendingOn G s p := fun p => receive_preserves_pending G step p
    refine ⟨?_, ?_, ?_⟩
    · intro p l f mode hMem
      rw [hLevPres]
      rw [hPend p] at hMem
      exact hWave.strictPending p l f mode hMem
    · intro p; rw [hPend p]; exact hWave.increasingWire p
    · intro e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
      rw [hPend e1] at h1; rw [hPend e2] at h2
      exact hWave.uniqueIncoming e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
  | respond j y =>
    exact nomatch y
  | stop j =>
    have hPend : ∀ p, pendingOn G t p = pendingOn G s p := by
      intro p
      have hWire : t (.inr p) = s (.inr p) := by
        have hP := step.2 (.inr p)
        simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
          PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
      have hNode : ∀ x, (t (.inl x)).inbox = (s (.inl x)).inbox ∧ (t (.inl x)).outbox = (s (.inl x)).outbox := by
        intro x
        have hP := step.2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [← hP]; exact ⟨rfl, rfl⟩
        · rcases hP with ⟨_, hEq⟩; rw [hEq]; exact ⟨rfl, rfl⟩
      simp [pendingOn, wirePackets, hWire, (hNode _).1, (hNode _).2]
    refine ⟨?_, ?_, ?_⟩
    · intro p l f mode hMem
      rw [hLevPres]
      rw [hPend p] at hMem
      exact hWave.strictPending p l f mode hMem
    · intro p; rw [hPend p]; exact hWave.increasingWire p
    · intro e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
      rw [hPend e1] at h1; rw [hPend e2] at h2
      exact hWave.uniqueIncoming e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
  | invoke j _ =>
    have hWire : ∀ p, t (.inr p) = s (.inr p) := by
      intro p
      have hP := step.2 (.inr p)
      simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
        PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
    have hInb : ∀ x, (t (.inl x)).inbox = (s (.inl x)).inbox := by
      intro x
      have hP := step.2 (.inl x)
      unfold Participates at hP
      split at hP
      · rw [← hP]
      · rcases hP with ⟨_, hEq⟩
        rw [hEq]; unfold wakeInput
        by_cases hStop : (s (.inl x)).stopped = true
        · simp [hStop]
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
          unfold wake
          by_cases hAsl : (s (.inl x)).phase = .asleep
          · simp only [hAsl, ↓reduceIte]
            cases least G.weight (G.incident x) <;> rfl
          · simp [hAsl]
    have hFilterEq : ∀ p, (pendingOn G t p).filterMap initiateLevel? =
        (pendingOn G s p).filterMap initiateLevel? := by
      intro p
      have hOut : (portPayloads p (t (.inl (G.source p))).outbox).filterMap initiateLevel? =
          (portPayloads p (s (.inl (G.source p))).outbox).filterMap initiateLevel? := by
        have hP := step.2 (.inl (G.source p))
        unfold Participates at hP
        split at hP
        · rw [← hP]
        · rcases hP with ⟨_, hEq⟩
          rw [hEq]; unfold wakeInput
          by_cases hStop : (s (.inl (G.source p))).stopped = true
          · simp [hStop]
          · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
            unfold wake
            by_cases hAsl : (s (.inl (G.source p))).phase = .asleep
            · simp only [hAsl, ↓reduceIte]
              cases hL : least G.weight (G.incident (G.source p)) with
              | none => rfl
              | some q =>
                simp only [emit, select, portPayloads, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
                by_cases hqp : q = p <;> simp [hqp, initiateLevel?]
            · simp [hAsl]
      simp [pendingOn, wirePackets, hWire p, hInb (G.target p), List.filterMap_append, hOut]
    have hMemInit : ∀ p l f mode, Packet.initiate l f mode ∈ pendingOn G t p ↔
        Packet.initiate l f mode ∈ pendingOn G s p := by
      intro p l f mode
      have hOutMem : Packet.initiate l f mode ∈ portPayloads p (t (.inl (G.source p))).outbox ↔
          Packet.initiate l f mode ∈ portPayloads p (s (.inl (G.source p))).outbox := by
        have hP := step.2 (.inl (G.source p))
        unfold Participates at hP
        split at hP
        · rw [← hP]
        · rcases hP with ⟨_, hEq⟩
          rw [hEq]; unfold wakeInput
          by_cases hStop : (s (.inl (G.source p))).stopped = true
          · simp [hStop]
          · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
            unfold wake
            by_cases hAsl : (s (.inl (G.source p))).phase = .asleep
            · simp only [hAsl, ↓reduceIte]
              cases hL : least G.weight (G.incident (G.source p)) with
              | none => rfl
              | some q =>
                simp only [emit, select, portPayloads, List.filterMap_append, List.filterMap_cons,
                  List.filterMap_nil, List.mem_append]
                by_cases hqp : q = p <;> simp [hqp]
            · simp [hAsl]
      simp [pendingOn, wirePackets, hWire p, hInb (G.target p), hOutMem]
    refine ⟨?_, ?_, ?_⟩
    · intro p l f mode hMem
      rw [hLevPres]
      exact hWave.strictPending p l f mode ((hMemInit p l f mode).mp hMem)
    · intro p; rw [hFilterEq p]; exact hWave.increasingWire p
    · intro e1 e2 l1 f1 m1 l2 f2 m2 hTgt h1 h2
      exact hWave.uniqueIncoming e1 e2 l1 f1 m1 l2 f2 m2 hTgt
        ((hMemInit e1 l1 f1 m1).mp h1) ((hMemInit e2 l2 f2 m2).mp h2)

/-- Under `StrictInitiateWave G (r.stateAt k)`, any `Initiate(l, f, mode)` at
the head of process `i`'s inbox at step `k` strictly exceeds `i`'s current level. -/
theorem strict_initiate_wave_strict_install
    (run : r.IsExecution (network G)) {k i p l f mode tail}
    (hWave : StrictInitiateWave G (r.stateAt k))
    (head : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail) :
    (r.stateAt k (.inl i)).level < l := by
  have hpSrc : G.source p = i :=
    (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
  have hTgt : G.target (G.reverse p) = i := (G.target_reverse p).trans hpSrc
  have hMem : Packet.initiate l f mode ∈ pendingOn G (r.stateAt k) (G.reverse p) := by
    unfold pendingOn
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hTgt, G.reverse_reverse, head]
    simp [portPayloads]
  have hLt := hWave.strictPending (G.reverse p) l f mode hMem
  rwa [hTgt] at hLt

/-- Under `StrictInitiateWave G (r.stateAt k)`, NO process's installed level
can decrease at step `k → k + 1`. -/
theorem strict_initiate_wave_no_level_drop
    (run : r.IsExecution (network G)) {k}
    (hWave : StrictInitiateWave G (r.stateAt k)) (i : Node) :
    (r.stateAt k (.inl i)).level ≤ (r.stateAt (k + 1) (.inl i)).level := by
  cases hEv : r.events.get? k with
  | none => simp [Path.stateAt, hEv]
  | some next =>
    obtain ⟨act, u⟩ := next
    have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
    rw [hPost]
    have hPart : Participates (process G i) (r.stateAt k (.inl i)) act (u (.inl i)) :=
      (run.2 k act u hEv).2 (.inl i)
    unfold Participates at hPart
    split at hPart
    · rw [← hPart]
    · have hMove : localStep G i (r.stateAt k (.inl i)) act (u (.inl i)) := hPart
      rcases local_level_cases hMove
          (sleeping_core_invariant.stateAt run k i)
          (coreless_level_invariant.stateAt run k i) with
        hEq | ⟨p, c, mode, tail, _, hHead⟩
      · rw [hEq]
      · exact (strict_initiate_wave_strict_install run hWave hHead).le


end DistributedAlgorithms.GHS.Protocol

