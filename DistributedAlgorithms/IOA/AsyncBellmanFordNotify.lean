import DistributedAlgorithms.IOA.AsyncBellmanFordDetectorLiveness

namespace DistributedAlgorithms.AsyncBellmanFord.Notify

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

noncomputable section

/-- Physical frames for Bellman–Ford with termination detection and non-root
notification: detector work/acknowledgment frames plus post-detection `notify`. -/
inductive Frame where
  | detector (frame : Detector.Frame)
  | notify
  deriving Nonempty

/-- Per-process state extending `Detector.Local` with post-detection flood and
one-shot shortest-distance announcement flags. -/
structure Local (Edge : Type) where
  det : Detector.Local Edge
  notified : Bool
  notifyPending : Edge → Bool
  announced : Bool

/-- Point-to-point actions:
- `.internal i false` is `Detector`'s non-root `returnToParent`;
- `.internal i true` is `Detector`'s root termination detection (which also seeds the `notify` flood);
- `.send e .notify` / `.receive e .notify` propagate completion from `root` to all reachable nodes;
- `.respond i d` is the one-shot exact shortest-distance announcement at node `i` (root or non-root). -/
abbrev Act (Node Edge : Type) := PointToPoint.Action Node Edge Frame Empty ℝ≥0 Bool

abbrev Config (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => Local Edge) Edge Frame

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node) (w : Weights G)

def start (i : Node) : Local Edge :=
  ⟨Detector.start G root i, false, fun _ => false, false⟩

def localAt (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)
def transit (s : Config Node Edge) (e : Edge) : List Frame := s (.inr e)

def localStep (i : Node) (s : Local Edge) : Act Node Edge → Local Edge → Prop
  | .send e (.detector f), t =>
      ∃ d', Detector.localStep G root w i s.det (.send e f) d' ∧
        t = {s with det := d'}
  | .receive e (.detector f), t =>
      ∃ d', Detector.localStep G root w i s.det (.receive e f) d' ∧
        t = {s with det := d'}
  | .internal j false, t =>
      ∃ d', Detector.localStep G root w i s.det (.internal j ()) d' ∧
        t = {s with det := d'}
  | .internal j true, t =>
      ∃ d', Detector.localStep G root w i s.det (.respond j ()) d' ∧
        t = {det := d', notified := true,
             notifyPending := fun e => decide (G.source e = i),
             announced := s.announced}
  | .send e .notify, t =>
      G.source e = i ∧ s.det.work.stopped = false ∧ s.notifyPending e = true ∧
        t = {s with notifyPending := Function.update s.notifyPending e false}
  | .receive e .notify, t =>
      G.target e = i ∧
        t = if s.det.work.stopped = false ∧ s.notified = false then
              {s with notified := true, notifyPending := fun d => decide (G.source d = i)}
            else s
  | .respond j d, t =>
      j = i ∧ s.det.work.stopped = false ∧ s.notified = true ∧ s.announced = false ∧
        s.det.work.distance = some d ∧
        t = {s with announced := true}
  | .stop j, t =>
      ∃ d', Detector.localStep G root w i s.det (.stop j) d' ∧
        t = {s with det := d'}
  | .invoke _ x, _ => nomatch x

def process (i : Node) : Automaton (Local Edge) (Act Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := s = start G root i
  step := localStep G root w i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x => exact x.elim
    | stop j =>
      obtain ⟨_, h, _⟩ := step
      have h' : (Detector.process G root w i).step s.det (.stop j) _ := h
      have := (Detector.process G root w i).step_labeled h'
      simpa [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using this
    | internal j b =>
      cases b
      · obtain ⟨_, h, _⟩ := step
        have jEq : j = i := h.1
        subst jEq
        simp [PointToPoint.role, PointToPoint.control]
      · obtain ⟨_, h, _⟩ := step
        have jEq : j = i := h.1
        subst jEq
        simp [PointToPoint.role, PointToPoint.control]
    | respond j d =>
      obtain ⟨rfl, _⟩ := step
      simp [PointToPoint.role, PointToPoint.control]
    | send e frame =>
      cases frame with
      | detector f =>
        obtain ⟨_, h, _⟩ := step
        have h' : (Detector.process G root w i).step s.det (.send e f) _ := h
        have := (Detector.process G root w i).step_labeled h'
        simpa [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using this
      | notify =>
        obtain ⟨here, _⟩ := step
        simp [PointToPoint.role, PointToPoint.control, here]
    | receive e frame =>
      cases frame with
      | detector f =>
        obtain ⟨_, h, _⟩ := step
        have h' : (Detector.process G root w i).step s.det (.receive e f) _ := h
        have := (Detector.process G root w i).step_labeled h'
        simpa [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using this
      | notify =>
        obtain ⟨here, _⟩ := step
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, here]
  input_enabled := by
    intro s a role
    cases a with
    | invoke _ x => exact x.elim
    | send | respond | internal =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at role
      split at role <;> contradiction
    | stop j =>
      have en : (Detector.process G root w i).role (.stop j) = .input := by
        simpa [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
      obtain ⟨d', hd'⟩ := (Detector.process G root w i).input_enabled s.det (.stop j) en
      exact ⟨{s with det := d'}, d', hd', rfl⟩
    | receive e frame =>
      cases frame with
      | detector f =>
        have en : (Detector.process G root w i).role (.receive e f) = .input := by
          simpa [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
        obtain ⟨d', hd'⟩ := (Detector.process G root w i).input_enabled s.det (.receive e f) en
        exact ⟨{s with det := d'}, d', hd', rfl⟩
      | notify =>
        have here : G.target e = i := by
          simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener] using role
        exact ⟨_, here, rfl⟩

def endpoints : PointToPoint.Endpoints G.toTopology (fun _ => Local Edge) Frame Empty ℝ≥0 Bool :=
  ⟨process G root w, fun _ _ => rfl⟩

noncomputable abbrev network : Automaton (Config Node Edge) (Act Node Edge) :=
  PointToPoint.network (endpoints G root w)

/-- Process task partition: detector jobs plus per-outgoing-edge notify send
and one-shot distance announcement. -/
abbrev Job (i : Node) := Detector.Job G i ⊕ (Detector.Outgoing G i ⊕ Unit)

def taskOf (i : Node) : Act Node Edge → Option (Job G i)
  | .send e (.detector f) => (Detector.taskOf G i (.send e f)).map Sum.inl
  | .internal j false => (Detector.taskOf G i (.internal j ())).map Sum.inl
  | .internal j true => (Detector.taskOf G i (.respond j ())).map Sum.inl
  | .send e .notify => if h : G.source e = i then some (.inr (.inl ⟨e, h⟩)) else none
  | .respond j _ => if j = i then some (.inr (.inr ())) else none
  | _ => none

def processTasks [Countable Edge] (i : Node) : TaskPartition (process G root w i) where
  Task := Job G i
  member c a := taskOf G i a = some c
  nonempty c := by
    cases c with
    | inl dj =>
      rcases dj with ⟨e, he⟩ | ⟨e, he⟩ | b
      · exact ⟨.send e (.detector (.work 0)), by simp [taskOf, Detector.taskOf, he]⟩
      · exact ⟨.send e (.detector .acknowledgment), by simp [taskOf, Detector.taskOf, he]⟩
      · cases b
        · exact ⟨.internal i false, by simp [taskOf, Detector.taskOf]⟩
        · exact ⟨.internal i true, by simp [taskOf, Detector.taskOf]⟩
    | inr nj =>
      rcases nj with ⟨e, he⟩ | u
      · exact ⟨.send e .notify, by simp [taskOf, he]⟩
      · cases u; exact ⟨.respond i 0, by simp [taskOf]⟩
  covers a := by
    cases a with
    | invoke _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, taskOf]
      split <;> simp
    | internal j b =>
      cases b <;> by_cases h : j = i <;>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
          PointToPoint.listener, taskOf, Detector.taskOf, h]
    | respond j d =>
      by_cases h : j = i <;>
        simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
          PointToPoint.listener, taskOf, h]
    | send e frame =>
      cases frame with
      | detector f =>
        cases f <;> by_cases h : G.source e = i <;>
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
            PointToPoint.listener, taskOf, Detector.taskOf, h]
      | notify =>
        by_cases h : G.source e = i <;>
          simp [LocallyControlled, process, PointToPoint.role, PointToPoint.control,
            PointToPoint.listener, taskOf, h]
  disjoint h1 h2 := Option.some.inj (h1.symm.trans h2)

abbrev tasks [Countable Node] [Countable Edge] : TaskPartition (network G root w) :=
  PointToPoint.tasks (endpoints G root w) (processTasks G root w)

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i, t)

/-- State projection to `Detector.Config`, filtering each FIFO to detector frames. -/
def detectorState (s : Config Node Edge) : Detector.Config Node Edge
  | .inl i => (localAt s i).det
  | .inr e => (transit s e).filterMap (fun | .detector f => some f | .notify => none)

/-- Action projection for non-notify actions onto `Detector.Act`. -/
def detectorAct : Act Node Edge → Detector.Act Node Edge
  | .invoke _ x => x.elim
  | .send e (.detector f) => .send e f
  | .receive e (.detector f) => .receive e f
  | .internal j false => .internal j ()
  | .internal j true => .respond j ()
  | .stop j => .stop j
  | .send e .notify => .send e .acknowledgment
  | .receive e .notify => .receive e .acknowledgment
  | .respond j _ => .respond j ()

/-- A `Notify` state has zero notification activity before root completes detection. -/
def QuietNotify (s : Config Node Edge) : Prop :=
  (∀ i, (localAt s i).notified = false ∧ (localAt s i).announced = false ∧
    ∀ e, (localAt s i).notifyPending e = false) ∧
  (∀ e, Frame.notify ∉ transit s e)

theorem familyRole_ne_absent_of {ι α : Type} {S : ι → Type} (f : ∀ i, Automaton (S i) α)
    {a : α} (i : ι) (h : (f i).role a ≠ .absent) : familyRole f a ≠ .absent :=
  fun habs => h ((familyRole_absent_iff f a).mp habs i)

theorem notify_local_step {s t : Config Node Edge} {i : Node} {a : Act Node Edge}
    (step : (network G root w).step s a t)
    (part : (process G root w i).role a ≠ .absent) :
    localStep G root w i (localAt s i) a (localAt t i) := by
  have mi := step.2 (.inl i)
  have h : (process G root w i).step (s (.inl i)) a (t (.inl i)) := by
    simpa [Participates, PointToPoint.family, endpoints, part] using mi
  exact h

theorem notify_local_unchanged {s t : Config Node Edge} {i : Node} {a : Act Node Edge}
    (step : (network G root w).step s a t)
    (npart : (process G root w i).role a = .absent) :
    localAt t i = localAt s i := by
  have mi := step.2 (.inl i)
  have h : t (.inl i) = s (.inl i) := by
    simpa [Participates, PointToPoint.family, endpoints, npart] using mi
  exact h

theorem notify_fifo_send {s t : Config Node Edge} {e : Edge} {f : Frame}
    (step : (network G root w).step s (.send e f) t) :
    transit t e = transit s e ++ [f] := by
  have me := step.2 (.inr e)
  have part : (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)).role (.send e f) ≠ .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
  have h : transit t e = transit s e ++ [f] := by
    simpa [transit, Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
      PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part] using me
  exact h

theorem notify_fifo_receive {s t : Config Node Edge} {e : Edge} {f : Frame}
    (step : (network G root w).step s (.receive e f) t) :
    transit s e = f :: transit t e := by
  have me := step.2 (.inr e)
  have part : (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)).role (.receive e f) ≠ .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
  have h : transit s e = f :: transit t e := by
    simpa [transit, Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
      PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part] using me
  exact h

theorem notify_fifo_unchanged {s t : Config Node Edge} {e : Edge} {a : Act Node Edge}
    (step : (network G root w).step s a t)
    (notSend : ∀ f, a ≠ .send e f) (notRecv : ∀ f, a ≠ .receive e f) :
    transit t e = transit s e := by
  have me := step.2 (.inr e)
  have npart : (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge)).role a = .absent := by
    cases a with
    | invoke _ x => exact x.elim
    | internal _ _ | respond _ _ | stop _ =>
      simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
    | send e' f =>
      have ne : e' ≠ e := fun h => notSend f (h ▸ rfl)
      simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, ne]
    | receive e' f =>
      have ne : e' ≠ e := fun h => notRecv f (h ▸ rfl)
      simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, ne]
  have h : t (.inr e) = s (.inr e) := by
    simpa [Participates, PointToPoint.family, npart] using me
  exact h

/-- While no root-detection event `.internal root true` has fired, `QuietNotify`
holds and no notify-layer action (`.send _ .notify`, `.receive _ .notify`,
`.respond _ _`) can ever occur. -/
theorem quiet_notify_before_root_detect {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) :
    ∀ k, (∀ j < k, ∀ u, r.events.get? j ≠ some (.internal root true, u)) →
      QuietNotify (r.stateAt k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i => ?_, fun e => ?_⟩
    · have hi : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
      rw [hi]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    · have he : transit (r.stateAt 0) e = [] := run.1 (.inr e)
      rw [he]
      exact List.not_mem_nil
  | succ k ih =>
    intro noDet
    have qk := ih (fun j jk u => noDet j (Nat.lt_succ_of_lt jk) u)
    cases ev : r.events.get? k with
    | none =>
      have stEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, ev]
      rwa [stEq]
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (k + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 k a t ev
      cases a with
      | invoke _ x => exact x.elim
      | send e frame =>
        cases frame with
        | notify =>
          have hs := notify_local_step G root w hstep (i := G.source e)
            (by simp [process, PointToPoint.role, PointToPoint.control])
          have hpend := hs.2.2.1
          rw [(qk.1 (G.source e)).2.2 e] at hpend
          cases hpend
        | detector f =>
          refine ⟨fun i => ?_, fun e' => ?_⟩
          · by_cases src : G.source e = i
            · have hs := notify_local_step G root w hstep (i := i)
                (by simp [process, PointToPoint.role, PointToPoint.control, src])
              obtain ⟨_, _, ht⟩ := hs
              simpa [ht] using qk.1 i
            · have heq := notify_local_unchanged G root w hstep (i := i)
                (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src])
              simpa [heq] using qk.1 i
          · by_cases ee : e' = e
            · subst e'
              rw [notify_fifo_send G root w hstep]
              simp [qk.2 e]
            · rw [notify_fifo_unchanged G root w hstep (fun _ h => ee (PointToPoint.Action.send.inj h).1.symm) (fun _ h => by cases h)]
              exact qk.2 e'
      | receive e frame =>
        cases frame with
        | notify =>
          have hq := notify_fifo_receive G root w hstep
          have hmem : Frame.notify ∈ transit (r.stateAt k) e := by rw [hq]; exact List.mem_cons_self ..
          exact (qk.2 e hmem).elim
        | detector f =>
          refine ⟨fun i => ?_, fun e' => ?_⟩
          · by_cases tgt : G.target e = i
            · have hs := notify_local_step G root w hstep (i := i)
                (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
              obtain ⟨_, _, ht⟩ := hs
              simpa [ht] using qk.1 i
            · have heq := notify_local_unchanged G root w hstep (i := i)
                (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
              simpa [heq] using qk.1 i
          · by_cases ee : e' = e
            · subst e'
              have hq := notify_fifo_receive G root w hstep
              intro hmem
              exact qk.2 e (by rw [hq]; exact List.mem_cons_of_mem _ hmem)
            · rw [notify_fifo_unchanged G root w hstep (fun _ h => by cases h) (fun _ h => ee (PointToPoint.Action.receive.inj h).1.symm)]
              exact qk.2 e'
      | respond j d =>
        have hs := notify_local_step G root w hstep (i := j)
          (by simp [process, PointToPoint.role, PointToPoint.control])
        have hnot := hs.2.2.1
        rw [(qk.1 j).1] at hnot
        cases hnot
      | internal j b =>
        cases b with
        | true =>
          have hs := notify_local_step G root w hstep (i := j)
            (by simp [process, PointToPoint.role, PointToPoint.control])
          obtain ⟨_, hdet, _⟩ := hs
          have jRoot : j = root := hdet.2.1
          subst jRoot
          exact (noDet k (Nat.lt_succ_self k) t ev).elim
        | false =>
          refine ⟨fun i => ?_, fun e' => ?_⟩
          · by_cases ji : j = i
            · subst ji
              have hs := notify_local_step G root w hstep (i := j)
                (by simp [process, PointToPoint.role, PointToPoint.control])
              obtain ⟨_, _, ht⟩ := hs
              simpa [ht] using qk.1 j
            · have heq := notify_local_unchanged G root w hstep (i := i)
                (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji])
              simpa [heq] using qk.1 i
          · rw [notify_fifo_unchanged G root w (e := e') hstep (fun _ h => by cases h) (fun _ h => by cases h)]
            exact qk.2 e'
      | stop j =>
        refine ⟨fun i => ?_, fun e' => ?_⟩
        · by_cases ji : j = i
          · subst ji
            have hs := notify_local_step G root w hstep (i := j)
              (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener])
            obtain ⟨_, _, ht⟩ := hs
            simpa [ht] using qk.1 j
          · have heq := notify_local_unchanged G root w hstep (i := i)
              (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji])
            simpa [heq] using qk.1 i
        · rw [notify_fifo_unchanged G root w (e := e') hstep (fun _ h => by cases h) (fun _ h => by cases h)]
          exact qk.2 e'

/-- Any step from a `QuietNotify` state projects to a `Detector.network` step. -/
theorem quiet_step_projects_to_detector {s t : Config Node Edge} {a : Act Node Edge}
    (quiet : QuietNotify s)
    (step : (network G root w).step s a t) :
    (Detector.network G root w).step (detectorState s) (detectorAct a) (detectorState t) := by
  cases a with
  | invoke _ x => exact x.elim
  | send e frame =>
    cases frame with
    | notify =>
      have hs := notify_local_step G root w step (i := G.source e)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have hpend := hs.2.2.1
      rw [(quiet.1 (G.source e)).2.2 e] at hpend
      cases hpend
    | detector f =>
      dsimp only [detectorAct]
      refine ⟨familyRole_ne_absent_of _ (.inl (G.source e))
        (by simp [PointToPoint.family, Detector.endpoints, Detector.process, PointToPoint.role, PointToPoint.control]), ?_⟩
      intro c
      cases c with
      | inl i =>
        by_cases src : G.source e = i
        · have hs := notify_local_step G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, src])
          obtain ⟨d', hd', ht⟩ := hs
          have part : (Detector.process G root w i).role (.send e f) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, src]
          simp only [Participates, PointToPoint.family, Detector.endpoints, part, ↓reduceIte, detectorState, ht]
          exact hd'
        · have heq := notify_local_unchanged G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src])
          have npart : (Detector.process G root w i).role (.send e f) = .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src]
          simp only [Participates, PointToPoint.family, Detector.endpoints, npart, ↓reduceIte, detectorState, heq]
          rfl
      | inr e' =>
        by_cases ee : e' = e
        · subst e'
          have hq := notify_fifo_send G root w step
          have part : (PointToPoint.fifo e : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.send e f) ≠ .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
          simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
            PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, detectorState, hq]
        · have hq := notify_fifo_unchanged G root w step (fun _ h => ee (PointToPoint.Action.send.inj h).1.symm) (fun _ h => by cases h)
          have npart : (PointToPoint.fifo e' : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.send e f) = .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
          simp only [Participates, PointToPoint.family, npart, ↓reduceIte, detectorState, hq]
          rfl
  | receive e frame =>
    cases frame with
    | notify =>
      have hq := notify_fifo_receive G root w step
      exact (quiet.2 e (by rw [hq]; exact List.mem_cons_self ..)).elim
    | detector f =>
      dsimp only [detectorAct]
      refine ⟨familyRole_ne_absent_of _ (.inr e)
        (by simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]), ?_⟩
      intro c
      cases c with
      | inl i =>
        by_cases tgt : G.target e = i
        · have hs := notify_local_step G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
          obtain ⟨d', hd', ht⟩ := hs
          have part : (Detector.process G root w i).role (.receive e f) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          simp only [Participates, PointToPoint.family, Detector.endpoints, part, ↓reduceIte, detectorState, ht]
          exact hd'
        · have heq := notify_local_unchanged G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
          have npart : (Detector.process G root w i).role (.receive e f) = .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          simp only [Participates, PointToPoint.family, Detector.endpoints, npart, ↓reduceIte, detectorState, heq]
          rfl
      | inr e' =>
        by_cases ee : e' = e
        · subst e'
          have hq := notify_fifo_receive G root w step
          simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
            PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, detectorState, hq]
        · have hq := notify_fifo_unchanged G root w step (fun _ h => by cases h) (fun _ h => ee (PointToPoint.Action.receive.inj h).1.symm)
          have npart : (PointToPoint.fifo e' : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.receive e f) = .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
          simp only [Participates, PointToPoint.family, npart, ↓reduceIte, detectorState, hq]
          rfl
  | respond j d =>
    have hs := notify_local_step G root w step (i := j)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    have hnot := hs.2.2.1
    rw [(quiet.1 j).1] at hnot
    cases hnot
  | internal j b =>
    cases b with
    | false =>
      dsimp only [detectorAct]
      refine ⟨familyRole_ne_absent_of _ (.inl j)
        (by simp [PointToPoint.family, Detector.endpoints, Detector.process, PointToPoint.role, PointToPoint.control]), ?_⟩
      intro c
      cases c with
      | inl i =>
        by_cases ji : j = i
        · subst ji
          have hs := notify_local_step G root w step (i := j)
            (by simp [process, PointToPoint.role, PointToPoint.control])
          obtain ⟨d', hd', ht⟩ := hs
          have part : (Detector.process G root w j).role (.internal j ()) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control]
          simp only [Participates, PointToPoint.family, Detector.endpoints, part, ↓reduceIte, detectorState, ht]
          exact hd'
        · have heq := notify_local_unchanged G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji])
          have npart : (Detector.process G root w i).role (.internal j ()) = .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji]
          simp only [Participates, PointToPoint.family, Detector.endpoints, npart, ↓reduceIte, detectorState, heq]
          rfl
      | inr e' =>
        have hq := notify_fifo_unchanged G root w (e := e') step (fun _ h => by cases h) (fun _ h => by cases h)
        have npart : (PointToPoint.fifo e' : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.internal j ()) = .absent := by
          simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
        simp only [Participates, PointToPoint.family, npart, ↓reduceIte, detectorState, hq]
        rfl
    | true =>
      dsimp only [detectorAct]
      refine ⟨familyRole_ne_absent_of _ (.inl j)
        (by simp [PointToPoint.family, Detector.endpoints, Detector.process, PointToPoint.role, PointToPoint.control]), ?_⟩
      intro c
      cases c with
      | inl i =>
        by_cases ji : j = i
        · subst ji
          have hs := notify_local_step G root w step (i := j)
            (by simp [process, PointToPoint.role, PointToPoint.control])
          obtain ⟨d', hd', ht⟩ := hs
          have part : (Detector.process G root w j).role (.respond j ()) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control]
          simp only [Participates, PointToPoint.family, Detector.endpoints, part, ↓reduceIte, detectorState, ht]
          exact hd'
        · have heq := notify_local_unchanged G root w step (i := i)
            (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji])
          have npart : (Detector.process G root w i).role (.respond j ()) = .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji]
          simp only [Participates, PointToPoint.family, Detector.endpoints, npart, ↓reduceIte, detectorState, heq]
          rfl
      | inr e' =>
        have hq := notify_fifo_unchanged G root w (e := e') step (fun _ h => by cases h) (fun _ h => by cases h)
        have npart : (PointToPoint.fifo e' : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.respond j ()) = .absent := by
          simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
        simp only [Participates, PointToPoint.family, npart, ↓reduceIte, detectorState, hq]
        rfl
  | stop j =>
    dsimp only [detectorAct]
    refine ⟨familyRole_ne_absent_of _ (.inl j)
      (by simp [PointToPoint.family, Detector.endpoints, Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]), ?_⟩
    intro c
    cases c with
    | inl i =>
      by_cases ji : j = i
      · subst ji
        have hs := notify_local_step G root w step (i := j)
          (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener])
        obtain ⟨d', hd', ht⟩ := hs
        have part : (Detector.process G root w j).role (.stop j) ≠ .absent := by
          simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
        simp only [Participates, PointToPoint.family, Detector.endpoints, part, ↓reduceIte, detectorState, ht]
        exact hd'
      · have heq := notify_local_unchanged G root w step (i := i)
          (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji])
        have npart : (Detector.process G root w i).role (.stop j) = .absent := by
          simp [Detector.process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, ji]
        simp only [Participates, PointToPoint.family, Detector.endpoints, npart, ↓reduceIte, detectorState, heq]
        rfl
    | inr e' =>
      have hq := notify_fifo_unchanged G root w (e := e') step (fun _ h => by cases h) (fun _ h => by cases h)
      have npart : (PointToPoint.fifo e' : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.stop j) = .absent := by
        simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
      simp only [Participates, PointToPoint.family, npart, ↓reduceIte, detectorState, hq]
      rfl


end

end DistributedAlgorithms.AsyncBellmanFord.Notify

