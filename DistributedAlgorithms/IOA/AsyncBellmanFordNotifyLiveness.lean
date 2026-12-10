import DistributedAlgorithms.IOA.AsyncBellmanFordNotify

namespace DistributedAlgorithms.AsyncBellmanFord.Notify

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

noncomputable section

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable (G : Wiring Node Edge) (root : Node) (w : Weights G)

/-- Index-for-index projection of a `Notify` path onto `Detector`. -/
def projectDetectorPath (r : Path (Config Node Edge) (Act Node Edge)) :
    Path (Detector.Config Node Edge) (Detector.Act Node Edge) :=
  ⟨detectorState r.start,
    ⟨fun k => (r.events.get? k).map (fun ev => (detectorAct ev.1, detectorState ev.2)),
      fun lt present => by
        simp only [Option.isSome_map] at present ⊢
        exact r.events.noHoles lt present⟩⟩

omit [DecidableEq Node] [DecidableEq Edge] in
theorem projectDetectorPath_state (r : Path (Config Node Edge) (Act Node Edge)) (k : Nat) :
    (projectDetectorPath r).stateAt k = detectorState (r.stateAt k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : r.events.get? k with
    | none => simpa [Path.stateAt, projectDetectorPath, h] using ih
    | some ev => simp [Path.stateAt, projectDetectorPath, h]

omit [DecidableEq Node] [DecidableEq Edge] in
theorem projectDetectorPath_event (r : Path (Config Node Edge) (Act Node Edge)) {k a t}
    (ev : r.events.get? k = some (a, t)) :
    (projectDetectorPath r).events.get? k = some (detectorAct a, detectorState t) := by
  change (r.events.get? k).map (fun e => (detectorAct e.1, detectorState e.2)) = _
  rw [ev]
  rfl

/-- Finite prefix of a path keeping only events at indices `< m`. -/
def truncatePath (r : Path (Config Node Edge) (Act Node Edge)) (m : Nat) :
    Path (Config Node Edge) (Act Node Edge) :=
  ⟨r.start,
    ⟨fun k => if k < m then r.events.get? k else none,
      fun {j k} jk present => by
        split at present
        · rename_i km
          rw [ite_eq_left (jk.trans km)]
          exact r.events.noHoles jk present
        · simp at present⟩⟩

omit [DecidableEq Node] [DecidableEq Edge] in
theorem truncatePath_state (r : Path (Config Node Edge) (Act Node Edge)) {m k : Nat} (km : k ≤ m) :
    (truncatePath r m).stateAt k = r.stateAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have km' : k < m := km
    have evEq : (truncatePath r m).events.get? k = r.events.get? k := by
      change (if k < m then r.events.get? k else none) = r.events.get? k
      rw [ite_eq_left km']
    cases h : r.events.get? k with
    | none =>
      simp only [Path.stateAt, evEq, h]
      exact ih km'.le
    | some ev =>
      simp only [Path.stateAt, evEq, h]

/-- In any stop-free fair execution of `Notify.network`, root must eventually
fire its detector-completion event `.internal root true`. -/
theorem root_detects_eventually [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge]
    {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k u, r.events.get? k = some (.internal root true, u) := by
  by_contra noDet
  push Not at noDet
  have allQuiet : ∀ k, QuietNotify (r.stateAt k) :=
    fun k => quiet_notify_before_root_detect G root w fair.1 k (fun j _ u => noDet j u)
  have detExec : (projectDetectorPath r).IsExecution (Detector.network G root w) := by
    refine ⟨?_, ?_⟩
    · intro c
      cases c with
      | inl i =>
        have hi : localAt r.start i = start G root i := fair.1.1 (.inl i)
        simp only [projectDetectorPath, detectorState, PointToPoint.family, Detector.endpoints, Detector.process]
        exact congrArg Local.det hi
      | inr e =>
        have he : transit r.start e = [] := fair.1.1 (.inr e)
        simp only [projectDetectorPath, detectorState, he, List.filterMap_nil, PointToPoint.family,
          PointToPoint.fifo, LabeledFIFO.channel, SerialFIFO.channel, SerialFIFO.single]
    · intro k a t hit
      change (r.events.get? k).map (fun e => (detectorAct e.1, detectorState e.2)) = some (a, t) at hit
      cases h : r.events.get? k with
      | none => simp [h] at hit
      | some ev =>
        rcases ev with ⟨a', t'⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        rw [projectDetectorPath_state]
        exact quiet_step_projects_to_detector G root w (allQuiet k) (fair.1.2 k a' t' h)
  have detLive : Detector.NoStops (projectDetectorPath r) := by
    intro k i t hit
    change (r.events.get? k).map (fun e => (detectorAct e.1, detectorState e.2)) = some (.stop i, t) at hit
    cases h : r.events.get? k with
    | none => simp [h] at hit
    | some ev =>
      rcases ev with ⟨a', t'⟩
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
      cases a' with
      | invoke _ x => exact x.elim
      | stop j =>
        simp [detectorAct] at hit
        exact live k j t' h
      | send _ frame => cases frame <;> simp [detectorAct] at hit
      | receive _ frame => cases frame <;> simp [detectorAct] at hit
      | internal _ b => cases b <;> simp [detectorAct] at hit
      | respond _ _ => simp [detectorAct] at hit
  have detFair : (projectDetectorPath r).IsFairExecution (Detector.tasks G root w) := by
    refine ⟨detExec, ?_⟩
    rintro ⟨c, job⟩
    cases c with
    | inl i =>
      rcases fair.2 ⟨.inl i, .inl job⟩ with occ | dis
      · left
        intro k
        obtain ⟨j, jk, a, t, ev, mem⟩ := occ k
        refine ⟨j, jk, detectorAct a, detectorState t, projectDetectorPath_event r ev, ?_⟩
        cases a with
        | invoke _ x => exact x.elim
        | stop _ | receive _ _ | respond _ _ =>
          simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
        | send e frame =>
          cases frame with
          | notify =>
            simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
          | detector f =>
            change Option.map Sum.inl (Detector.taskOf G i (.send e f)) = some (.inl job) at mem
            cases ht : Detector.taskOf G i (.send e f) with
            | none => simp [ht] at mem
            | some j' =>
              simp only [ht, Option.map_some, Option.some.injEq] at mem
              have jEq := Sum.inl.inj mem
              subst jEq
              exact ht
        | internal l b =>
          cases b
          · change Option.map Sum.inl (Detector.taskOf G i (.internal l ())) = some (.inl job) at mem
            cases ht : Detector.taskOf G i (.internal l ()) with
            | none => simp [ht] at mem
            | some j' =>
              simp only [ht, Option.map_some, Option.some.injEq] at mem
              have jEq := Sum.inl.inj mem
              subst jEq
              exact ht
          · change Option.map Sum.inl (Detector.taskOf G i (.respond l ())) = some (.inl job) at mem
            cases ht : Detector.taskOf G i (.respond l ()) with
            | none => simp [ht] at mem
            | some j' =>
              simp only [ht, Option.map_some, Option.some.injEq] at mem
              have jEq := Sum.inl.inj mem
              subst jEq
              exact ht
      · right
        intro k
        obtain ⟨j, jk, off⟩ := dis k
        refine ⟨j, jk, ?_⟩
        rintro ⟨a, t, mem, step⟩
        apply off
        cases a with
        | invoke _ x => exact x.elim
        | stop _ | receive _ _ =>
          simp [Detector.tasks, PointToPoint.tasks, familyTaskPartition,
            PointToPoint.localTasks, Detector.processTasks, Detector.taskOf] at mem
        | send e f =>
          have src : G.source e = i := by
            cases f <;> (by_cases h : G.source e = i <;>
              simp [Detector.tasks, PointToPoint.tasks, familyTaskPartition,
                PointToPoint.localTasks, Detector.processTasks, Detector.taskOf, h] at mem)
            all_goals exact h
          have partI : (Detector.process G root w i).role (.send e f) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control, src]
          have hstepI : Detector.localStep G root w i (localAt (r.stateAt j) i).det (.send e f) (t (.inl i)) := by
            have mi := step.2 (.inl i)
            rw [projectDetectorPath_state] at mi
            have h' : (Detector.process G root w i).step (localAt (r.stateAt j) i).det (.send e f) (t (.inl i)) := by
              simpa [Participates, PointToPoint.family, Detector.endpoints, partI, detectorState] using mi
            exact h'
          let t' : Config Node Edge := fun comp => match comp with
            | .inl v => if v = i then {localAt (r.stateAt j) i with det := t (.inl i)} else localAt (r.stateAt j) v
            | .inr e' => if e' = e then transit (r.stateAt j) e ++ [.detector f] else transit (r.stateAt j) e'
          refine ⟨.send e (.detector f), t', ?_, ?_, ?_⟩
          · change Option.map Sum.inl (Detector.taskOf G i (.send e f)) = some (.inl job)
            have hm : Detector.taskOf G i (.send e f) = some job := mem
            rw [hm]; rfl
          · exact familyRole_ne_absent_of _ (.inl i)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, src])
          · intro comp
            cases comp with
            | inl v =>
              by_cases vi : v = i
              · subst vi
                have part : (process G root w v).role (.send e (.detector f)) ≠ .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, src]
                simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                exact ⟨t (.inl v), hstepI, rfl⟩
              · have npart : (process G root w v).role (.send e (.detector f)) = .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src, Ne.symm vi]
                simp [Participates, PointToPoint.family, endpoints, npart, t', vi, localAt]
            | inr e' =>
              by_cases ee : e' = e
              · subst e'
                simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                  PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, transit, t']
                rfl
              · have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.send e (.detector f)) = .absent := by
                  simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
                simp [Participates, PointToPoint.family, npart, transit, t', ee]
        | internal l u =>
          cases u
          have li : l = i := by
            by_cases h : l = i
            · exact h
            · simp [Detector.tasks, PointToPoint.tasks, familyTaskPartition,
                PointToPoint.localTasks, Detector.processTasks, Detector.taskOf, h] at mem
          subst li
          have partI : (Detector.process G root w l).role (.internal l ()) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control]
          have hstepI : Detector.localStep G root w l (localAt (r.stateAt j) l).det (.internal l ()) (t (.inl l)) := by
            have mi := step.2 (.inl l)
            rw [projectDetectorPath_state] at mi
            have h' : (Detector.process G root w l).step (localAt (r.stateAt j) l).det (.internal l ()) (t (.inl l)) := by
              simpa [Participates, PointToPoint.family, Detector.endpoints, partI, detectorState] using mi
            exact h'
          let t' : Config Node Edge := fun comp => match comp with
            | .inl v => if v = l then {localAt (r.stateAt j) l with det := t (.inl l)} else localAt (r.stateAt j) v
            | .inr e' => transit (r.stateAt j) e'
          refine ⟨.internal l false, t', ?_, ?_, ?_⟩
          · change Option.map Sum.inl (Detector.taskOf G l (.internal l ())) = some (.inl job)
            have hm : Detector.taskOf G l (.internal l ()) = some job := mem
            rw [hm]; rfl
          · exact familyRole_ne_absent_of _ (.inl l)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
          · intro comp
            cases comp with
            | inl v =>
              by_cases vl : v = l
              · subst vl
                have part : (process G root w v).role (.internal v false) ≠ .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control]
                simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                exact ⟨t (.inl v), hstepI, rfl⟩
              · have npart : (process G root w v).role (.internal l false) = .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm vl]
                simp [Participates, PointToPoint.family, endpoints, npart, t', vl, localAt]
            | inr e' =>
              have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.internal l false) = .absent := by
                simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
              simp [Participates, PointToPoint.family, npart, transit, t']
        | respond l u =>
          cases u
          have li : l = i := by
            by_cases h : l = i
            · exact h
            · simp [Detector.tasks, PointToPoint.tasks, familyTaskPartition,
                PointToPoint.localTasks, Detector.processTasks, Detector.taskOf, h] at mem
          subst li
          have partI : (Detector.process G root w l).role (.respond l ()) ≠ .absent := by
            simp [Detector.process, PointToPoint.role, PointToPoint.control]
          have hstepI : Detector.localStep G root w l (localAt (r.stateAt j) l).det (.respond l ()) (t (.inl l)) := by
            have mi := step.2 (.inl l)
            rw [projectDetectorPath_state] at mi
            have h' : (Detector.process G root w l).step (localAt (r.stateAt j) l).det (.respond l ()) (t (.inl l)) := by
              simpa [Participates, PointToPoint.family, Detector.endpoints, partI, detectorState] using mi
            exact h'
          let t' : Config Node Edge := fun comp => match comp with
            | .inl v => if v = l then
                {det := t (.inl l), notified := true,
                 notifyPending := fun e => decide (G.source e = l),
                 announced := (localAt (r.stateAt j) l).announced}
                else localAt (r.stateAt j) v
            | .inr e' => transit (r.stateAt j) e'
          refine ⟨.internal l true, t', ?_, ?_, ?_⟩
          · change Option.map Sum.inl (Detector.taskOf G l (.respond l ())) = some (.inl job)
            have hm : Detector.taskOf G l (.respond l ()) = some job := mem
            rw [hm]; rfl
          · exact familyRole_ne_absent_of _ (.inl l)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
          · intro comp
            cases comp with
            | inl v =>
              by_cases vl : v = l
              · subst vl
                have part : (process G root w v).role (.internal v true) ≠ .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control]
                simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                exact ⟨t (.inl v), hstepI, rfl⟩
              · have npart : (process G root w v).role (.internal l true) = .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm vl]
                simp [Participates, PointToPoint.family, endpoints, npart, t', vl, localAt]
            | inr e' =>
              have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.internal l true) = .absent := by
                simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
              simp [Participates, PointToPoint.family, npart, transit, t']
    | inr e =>
      rcases fair.2 ⟨.inr e, ()⟩ with occ | dis
      · left
        intro k
        obtain ⟨j, jk, a, t, ev, mem⟩ := occ k
        obtain ⟨f, hdec⟩ := mem
        cases a with
        | invoke _ x => exact x.elim
        | send _ _ | internal _ _ | respond _ _ | stop _ => simp [PointToPoint.port] at hdec
        | receive e' frame =>
          have eEq : e' = e := by
            by_cases eq : e' = e
            · exact eq
            · simp [PointToPoint.port, eq] at hdec
          subst e'
          cases frame with
          | notify =>
            have hq := notify_fifo_receive G root w (fair.1.2 j _ t ev)
            exact ((allQuiet j).2 e (by rw [hq]; exact List.mem_cons_self ..)).elim
          | detector df =>
            refine ⟨j, jk, .receive e df, detectorState t, projectDetectorPath_event r ev, df, by simp [PointToPoint.port]⟩
      · right
        intro k
        obtain ⟨j, jk, off⟩ := dis k
        refine ⟨j, jk, ?_⟩
        rintro ⟨a, t, ⟨df, hdec⟩, step⟩
        cases a with
        | invoke _ x => exact x.elim
        | send _ _ | internal _ _ | respond _ _ | stop _ => simp [PointToPoint.port] at hdec
        | receive e' df' =>
          have eEq : e' = e := by
            by_cases eq : e' = e
            · exact eq
            · simp [PointToPoint.port, eq] at hdec
          subst e'
          have partE : (PointToPoint.fifo e : Automaton (List Detector.Frame) (Detector.Act Node Edge)).role (.receive e df') ≠ .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
          have hqDet : (transit (r.stateAt j) e).filterMap (fun | .detector f => some f | .notify => none) = df' :: t (.inr e) := by
            have me := step.2 (.inr e)
            rw [projectDetectorPath_state] at me
            simp only [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
              PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, ↓reduceIte, detectorState] at me
            obtain ⟨⟨port, df0⟩, hdec', hstep'⟩ := me
            simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
            obtain ⟨rfl, rfl⟩ := hdec'
            exact hstep'.2
          cases hq : transit (r.stateAt j) e with
          | nil => simp [hq] at hqDet
          | cons hd tl =>
            have enRecv : (process G root w (G.target e)).role (.receive e hd) = .input := by
              simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
            obtain ⟨u, hu⟩ := (process G root w (G.target e)).input_enabled (localAt (r.stateAt j) (G.target e)) (.receive e hd) enRecv
            let t' : Config Node Edge := fun comp => match comp with
              | .inl v => if v = G.target e then u else localAt (r.stateAt j) v
              | .inr e'' => if e'' = e then tl else transit (r.stateAt j) e''
            apply off
            refine ⟨.receive e hd, t', ⟨hd, by simp [PointToPoint.port]⟩, ?_, ?_⟩
            · exact familyRole_ne_absent_of _ (.inr e)
                (by simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single])
            · intro comp
              cases comp with
              | inl v =>
                by_cases vt : v = G.target e
                · subst vt
                  have part : (process G root w (G.target e)).role (.receive e hd) ≠ .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
                  simpa [Participates, PointToPoint.family, endpoints, part, t', localAt] using hu
                · have npart : (process G root w v).role (.receive e hd) = .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm vt]
                  simp [Participates, PointToPoint.family, endpoints, npart, t', vt, localAt]
              | inr e'' =>
                by_cases ee : e'' = e
                · subst e''
                  simp only [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                    PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, ↓reduceIte, t']
                  exact ⟨(.receive, hd), rfl, by dsimp; exact ⟨rfl, hq⟩⟩
                · have npart : (PointToPoint.fifo e'' : Automaton (List Frame) (Act Node Edge)).role (.receive e hd) = .absent := by
                    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
                  simp [Participates, PointToPoint.family, npart, transit, t', ee]
  obtain ⟨k, tDet, rep, _, _⟩ := Detector.fair_reports_exactly_once detFair detLive
  change (r.events.get? k).map (fun e => (detectorAct e.1, detectorState e.2)) = some (.respond root (), tDet) at rep
  cases hk : r.events.get? k with
  | none => simp [hk] at rep
  | some ev =>
    rcases ev with ⟨a, t⟩
    simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at rep
    cases a with
    | invoke _ x => exact x.elim
    | send _ frame => cases frame <;> simp [detectorAct] at rep
    | receive _ frame => cases frame <;> simp [detectorAct] at rep
    | stop _ => simp [detectorAct] at rep
    | internal j b =>
      cases b with
      | false => simp [detectorAct] at rep
      | true =>
        simp only [detectorAct, PointToPoint.Action.respond.injEq] at rep
        obtain ⟨⟨rfl, _⟩, _⟩ := rep
        exact noDet k t hk
    | respond j d =>
      have hs := notify_local_step G root w (fair.1.2 k (.respond j d) t hk) (i := j)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have hnot := hs.2.2.1
      rw [((allQuiet k).1 j).1] at hnot
      cases hnot

def isWorkFrame : Frame → Bool
  | .detector (.work _) => true
  | _ => false

def NoWorkLeft (s : Config Node Edge) : Prop :=
  ∀ e, (localAt s (G.source e)).det.work.pending e = [] ∧
    (transit s e).countP isWorkFrame = 0

/-- Once all `work` queues and in-transit `work` frames are empty, they stay
empty forever and every node's `det.work.distance` is permanently frozen. -/
theorem no_work_and_distances_frozen {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) {k : Nat}
    (done : NoWorkLeft G (r.stateAt k)) :
    ∀ j ≥ k, NoWorkLeft G (r.stateAt j) ∧
      ∀ i, (localAt (r.stateAt j) i).det.work.distance =
        (localAt (r.stateAt k) i).det.work.distance := by
  intro j hj
  induction hj with
  | refl => exact ⟨done, fun _ => rfl⟩
  | @step m _ ih =>
    obtain ⟨noW, distEq⟩ := ih
    cases ev : r.events.get? m with
    | none =>
      have stEq : r.stateAt (m + 1) = r.stateAt m := by simp [Path.stateAt, ev]
      rw [stEq]
      exact ⟨noW, distEq⟩
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (m + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 m a t ev
      -- Helper: no `.work` frame can be sent or received from `r.stateAt m`.
      have noSendWork : ∀ e est, a ≠ .send e (.detector (.work est)) := by
        rintro e est rfl
        have hs := notify_local_step G root w hstep (i := G.source e)
          (by simp [process, PointToPoint.role, PointToPoint.control])
        obtain ⟨_, ⟨_, _, _, tail, hpend, _⟩, _⟩ := hs
        rw [(noW e).1] at hpend
        cases hpend
      have noRecvWork : ∀ e est, a ≠ .receive e (.detector (.work est)) := by
        rintro e est rfl
        have hq := notify_fifo_receive G root w hstep
        have hc := (noW e).2
        rw [hq] at hc
        simp [isWorkFrame] at hc
      have workUnchanged (i : Node) : (localAt t i).det.work = (localAt (r.stateAt m) i).det.work ∨
          (localAt t i).det.work = {(localAt (r.stateAt m) i).det.work with stopped := true} := by
        by_cases part : (process G root w i).role a = .absent
        · left
          rw [notify_local_unchanged G root w hstep part]
        · have hs := notify_local_step G root w hstep part
          cases a with
          | invoke _ x => exact x.elim
          | send e frame =>
            cases frame with
            | notify => obtain ⟨_, _, _, ht⟩ := hs; left; simp [ht]
            | detector f =>
              cases f with
              | work est => exact (noSendWork e est rfl).elim
              | acknowledgment => obtain ⟨d', ⟨_, _, _, hd'⟩, ht⟩ := hs; left; simp [ht, hd', Detector.ackSent]
          | receive e frame =>
            cases frame with
            | notify =>
              obtain ⟨_, ht⟩ := hs
              left
              by_cases c : (localAt (r.stateAt m) i).det.work.stopped = false ∧ (localAt (r.stateAt m) i).notified = false <;>
                simp [ht, c]
            | detector f =>
              cases f with
              | work est => exact (noRecvWork e est rfl).elim
              | acknowledgment => obtain ⟨d', ⟨_, hd'⟩, ht⟩ := hs; left; simp [ht, hd', Detector.ackReceived]
          | internal j b =>
            cases b with
            | false => obtain ⟨d', ⟨_, _, _, _, e, _, hd'⟩, ht⟩ := hs; left; simp [ht, hd', Detector.returnToParent]
            | true => obtain ⟨d', ⟨_, _, _, _, _, hd'⟩, ht⟩ := hs; left; simp [ht, hd']
          | respond j d => obtain ⟨_, _, _, _, _, ht⟩ := hs; left; simp [ht]
          | stop j => obtain ⟨d', ⟨_, hd'⟩, ht⟩ := hs; right; simp [ht, hd']
      refine ⟨fun e => ⟨?_, ?_⟩, fun i => ?_⟩
      · rcases workUnchanged (G.source e) with h | h <;> rw [h]
        · exact (noW e).1
        · exact (noW e).1
      · cases a with
        | invoke _ x => exact x.elim
        | send e' frame =>
          by_cases ee : e' = e
          · subst e'
            rw [notify_fifo_send G root w hstep, List.countP_append, (noW e).2]
            cases frame with
            | notify => simp [isWorkFrame]
            | detector f =>
              cases f with
              | work est => exact (noSendWork e est rfl).elim
              | acknowledgment => simp [isWorkFrame]
          · rw [notify_fifo_unchanged G root w hstep (fun _ h => ee (PointToPoint.Action.send.inj h).1) (fun _ h => by cases h)]
            exact (noW e).2
        | receive e' frame =>
          by_cases ee : e' = e
          · subst e'
            have hq := notify_fifo_receive G root w hstep
            have hc := (noW e).2
            rw [hq, List.countP_cons] at hc
            omega
          · rw [notify_fifo_unchanged G root w hstep (fun _ h => by cases h) (fun _ h => ee (PointToPoint.Action.receive.inj h).1)]
            exact (noW e).2
        | internal _ _ | respond _ _ | stop _ =>
          rw [notify_fifo_unchanged G root w (e := e) hstep (fun _ h => by cases h) (fun _ h => by cases h)]
          exact (noW e).2
      · rcases workUnchanged i with h | h <;> rw [h]
        · exact distEq i
        · exact distEq i

/-- Monotonicity of `notified`, `announced`, and reachability of all notified
nodes and in-transit `notify` frames. -/
theorem notified_and_announced_invariants {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) :
    ∀ m,
      (∀ i, (localAt (r.stateAt m) i).notified = true →
        (∃ c, WalkCost G w root i c) ∧
        ∀ e, G.source e = i →
          (localAt (r.stateAt m) i).notifyPending e = true ∨
            ∃ s < m, ∃ t, r.events.get? s = some (.send e .notify, t)) ∧
      (∀ i e, (localAt (r.stateAt m) i).notifyPending e = true →
        G.source e = i ∧ ∃ c, WalkCost G w root i c) ∧
      (∀ e, Frame.notify ∈ transit (r.stateAt m) e → ∃ c, WalkCost G w root (G.source e) c) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun i hn => ?_, fun i e hp => ?_, fun e hm => ?_⟩
    · have hi : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
      rw [hi] at hn; cases hn
    · have hi : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
      rw [hi] at hp; cases hp
    · have he : transit (r.stateAt 0) e = [] := run.1 (.inr e)
      rw [he] at hm; cases hm
  | succ m ih =>
    obtain ⟨ihNot, ihPend, ihTrans⟩ := ih
    cases ev : r.events.get? m with
    | none =>
      have stEq : r.stateAt (m + 1) = r.stateAt m := by simp [Path.stateAt, ev]
      rw [stEq]
      refine ⟨fun i hn => ⟨(ihNot i hn).1, fun e he => ?_⟩, ihPend, ihTrans⟩
      rcases (ihNot i hn).2 e he with p | ⟨s, sm, rest⟩
      · exact Or.inl p
      · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (m + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 m a t ev
      have liftOld {i : Node} (heq : localAt t i = localAt (r.stateAt m) i) :
          ((localAt t i).notified = true →
            (∃ c, WalkCost G w root i c) ∧
            ∀ e, G.source e = i →
              (localAt t i).notifyPending e = true ∨
                ∃ s < m + 1, ∃ u, r.events.get? s = some (.send e .notify, u)) ∧
          (∀ e, (localAt t i).notifyPending e = true →
            G.source e = i ∧ ∃ c, WalkCost G w root i c) := by
        rw [heq]
        refine ⟨fun hn => ⟨(ihNot i hn).1, fun e he => ?_⟩, ihPend i⟩
        rcases (ihNot i hn).2 e he with p | ⟨s, sm, rest⟩
        · exact Or.inl p
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
      have localCase (i : Node) :
          ((localAt t i).notified = true →
            (∃ c, WalkCost G w root i c) ∧
            ∀ e, G.source e = i →
              (localAt t i).notifyPending e = true ∨
                ∃ s < m + 1, ∃ u, r.events.get? s = some (.send e .notify, u)) ∧
          (∀ e, (localAt t i).notifyPending e = true →
            G.source e = i ∧ ∃ c, WalkCost G w root i c) := by
        by_cases part : (process G root w i).role a = .absent
        · exact liftOld (notify_local_unchanged G root w hstep part)
        · have hs := notify_local_step G root w hstep part
          cases a with
          | invoke _ x => exact x.elim
          | send e frame =>
            cases frame with
            | detector f =>
              obtain ⟨_, _, ht⟩ := hs
              refine ⟨fun hn => ?_, fun e' hp => ?_⟩
              · rw [ht] at hn ⊢
                refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
                rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
                · exact Or.inl p
                · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
              · rw [ht] at hp; exact ihPend i e' hp
            | notify =>
              obtain ⟨src, _, pendE, ht⟩ := hs
              refine ⟨fun hn => ?_, fun e' hp => ?_⟩
              · rw [ht] at hn ⊢
                refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
                by_cases ee : e' = e
                · subst e'
                  exact Or.inr ⟨m, Nat.lt_succ_self m, t, ev⟩
                · rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
                  · exact Or.inl (by simp [Function.update, ee, p])
                  · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
              · rw [ht] at hp
                by_cases ee : e' = e
                · subst e'; simp [Function.update] at hp
                · simp [Function.update, ee] at hp
                  exact ihPend i e' hp
          | receive e frame =>
            cases frame with
            | detector f =>
              obtain ⟨_, _, ht⟩ := hs
              refine ⟨fun hn => ?_, fun e' hp => ?_⟩
              · rw [ht] at hn ⊢
                refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
                rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
                · exact Or.inl p
                · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
              · rw [ht] at hp; exact ihPend i e' hp
            | notify =>
              obtain ⟨tgt, ht⟩ := hs
              by_cases cond : (localAt (r.stateAt m) i).det.work.stopped = false ∧
                  (localAt (r.stateAt m) i).notified = false
              · have hq := notify_fifo_receive G root w hstep
                have reachSrc := ihTrans e (by rw [hq]; exact List.mem_cons_self ..)
                obtain ⟨c, wc⟩ := reachSrc
                have reachI : ∃ c', WalkCost G w root i c' :=
                  ⟨c + w.cost e, tgt ▸ WalkCost.extend wc⟩
                rw [ht, ite_eq_left cond]
                refine ⟨fun _ => ⟨reachI, fun e' he' => Or.inl (by simp [he'])⟩, fun e' hp => ?_⟩
                have he' : G.source e' = i := by simpa using hp
                exact ⟨he', reachI⟩
              · exact liftOld (by rw [ht, ite_eq_right cond])
          | internal j b =>
            cases b with
            | false =>
              obtain ⟨_, _, ht⟩ := hs
              refine ⟨fun hn => ?_, fun e' hp => ?_⟩
              · rw [ht] at hn ⊢
                refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
                rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
                · exact Or.inl p
                · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
              · rw [ht] at hp; exact ihPend i e' hp
            | true =>
              obtain ⟨_, hdet, ht⟩ := hs
              have iRoot : i = root := hdet.2.1
              have reachRoot : ∃ c, WalkCost G w root i c := ⟨0, iRoot ▸ WalkCost.zero⟩
              rw [ht]
              refine ⟨fun _ => ⟨reachRoot, fun e' he' => Or.inl (by simp [he'])⟩, fun e' hp => ?_⟩
              have he' : G.source e' = i := by simpa using hp
              exact ⟨he', reachRoot⟩
          | respond j d =>
            obtain ⟨_, _, _, _, _, ht⟩ := hs
            refine ⟨fun hn => ?_, fun e' hp => ?_⟩
            · rw [ht] at hn ⊢
              refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
              rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
              · exact Or.inl p
              · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
            · rw [ht] at hp; exact ihPend i e' hp
          | stop j =>
            obtain ⟨_, _, ht⟩ := hs
            refine ⟨fun hn => ?_, fun e' hp => ?_⟩
            · rw [ht] at hn ⊢
              refine ⟨(ihNot i hn).1, fun e' he' => ?_⟩
              rcases (ihNot i hn).2 e' he' with p | ⟨s, sm, rest⟩
              · exact Or.inl p
              · exact Or.inr ⟨s, Nat.lt_succ_of_lt sm, rest⟩
            · rw [ht] at hp; exact ihPend i e' hp
      refine ⟨fun i => (localCase i).1, fun i => (localCase i).2, fun e hmem => ?_⟩
      cases a with
      | invoke _ x => exact x.elim
      | send e' frame =>
        by_cases ee : e' = e
        · subst e'
          rw [notify_fifo_send G root w hstep, List.mem_append] at hmem
          rcases hmem with old | here
          · exact ihTrans e old
          · cases frame with
            | detector _ => simp at here
            | notify =>
              have hs := notify_local_step G root w hstep (i := G.source e)
                (by simp [process, PointToPoint.role, PointToPoint.control])
              exact (ihPend (G.source e) e hs.2.2.1).2
        · rw [notify_fifo_unchanged G root w hstep (fun _ h => ee (PointToPoint.Action.send.inj h).1) (fun _ h => by cases h)] at hmem
          exact ihTrans e hmem
      | receive e' frame =>
        by_cases ee : e' = e
        · subst e'
          have hq := notify_fifo_receive G root w hstep
          exact ihTrans e (by rw [hq]; exact List.mem_cons_of_mem _ hmem)
        · rw [notify_fifo_unchanged G root w hstep (fun _ h => by cases h) (fun _ h => ee (PointToPoint.Action.receive.inj h).1)] at hmem
          exact ihTrans e hmem
      | internal _ _ | respond _ _ | stop _ =>
        rw [notify_fifo_unchanged G root w (e := e) hstep (fun _ h => by cases h) (fun _ h => by cases h)] at hmem
        exact ihTrans e hmem

private theorem notified_persists {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) {i : Node} {m n : Nat} (mn : m ≤ n)
    (hn : (localAt (r.stateAt m) i).notified = true) :
    (localAt (r.stateAt n) i).notified = true := by
  induction mn with
  | refl => exact hn
  | @step k _ ih =>
    cases ev : r.events.get? k with
    | none => simpa [Path.stateAt, ev] using ih
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (k + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 k a t ev
      by_cases part : (process G root w i).role a = .absent
      · rwa [notify_local_unchanged G root w hstep part]
      · have hs := notify_local_step G root w hstep part
        cases a with
        | invoke _ x => exact x.elim
        | send _ frame =>
          cases frame with
          | detector _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | notify => obtain ⟨_, _, _, ht⟩ := hs; rwa [ht]
        | receive _ frame =>
          cases frame with
          | detector _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | notify =>
            obtain ⟨_, ht⟩ := hs
            rw [ht]
            by_cases c : (localAt (r.stateAt k) i).det.work.stopped = false ∧
                (localAt (r.stateAt k) i).notified = false <;>
              simp [c, ih]
        | internal _ b =>
          cases b with
          | false => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | true => obtain ⟨_, _, ht⟩ := hs; simp [ht]
        | respond _ _ => obtain ⟨_, _, _, _, _, ht⟩ := hs; rwa [ht]
        | stop _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]

private theorem announced_persists {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) {i : Node} {m n : Nat} (mn : m ≤ n)
    (ha : (localAt (r.stateAt m) i).announced = true) :
    (localAt (r.stateAt n) i).announced = true := by
  induction mn with
  | refl => exact ha
  | @step k _ ih =>
    cases ev : r.events.get? k with
    | none => simpa [Path.stateAt, ev] using ih
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (k + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 k a t ev
      by_cases part : (process G root w i).role a = .absent
      · rwa [notify_local_unchanged G root w hstep part]
      · have hs := notify_local_step G root w hstep part
        cases a with
        | invoke _ x => exact x.elim
        | send _ frame =>
          cases frame with
          | detector _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | notify => obtain ⟨_, _, _, ht⟩ := hs; rwa [ht]
        | receive _ frame =>
          cases frame with
          | detector _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | notify =>
            obtain ⟨_, ht⟩ := hs
            rw [ht]
            by_cases c : (localAt (r.stateAt k) i).det.work.stopped = false ∧
                (localAt (r.stateAt k) i).notified = false <;>
              simp [c, ih]
        | internal _ b =>
          cases b with
          | false => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
          | true => obtain ⟨_, _, ht⟩ := hs; rwa [ht]
        | respond _ _ => obtain ⟨_, _, _, _, _, ht⟩ := hs; simp [ht]
        | stop _ => obtain ⟨_, _, ht⟩ := hs; rwa [ht]

private theorem announced_has_respond {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) {i : Node} {m : Nat}
    (ha : (localAt (r.stateAt m) i).announced = true) :
    ∃ j < m, ∃ d t, r.events.get? j = some (.respond i d, t) := by
  induction m with
  | zero =>
    have hi : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [hi] at ha; cases ha
  | succ m ih =>
    cases ev : r.events.get? m with
    | none =>
      have stEq : r.stateAt (m + 1) = r.stateAt m := by simp [Path.stateAt, ev]
      rw [stEq] at ha
      obtain ⟨j, jm, rest⟩ := ih ha
      exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (m + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq] at ha
      have hstep := run.2 m a t ev
      by_cases part : (process G root w i).role a = .absent
      · rw [notify_local_unchanged G root w hstep part] at ha
        obtain ⟨j, jm, rest⟩ := ih ha
        exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
      · have hs := notify_local_step G root w hstep part
        cases a with
        | invoke _ x => exact x.elim
        | respond j d =>
          obtain ⟨rfl, _⟩ := hs
          exact ⟨m, Nat.lt_succ_self m, d, t, ev⟩
        | send _ frame =>
          cases frame with
          | detector _ =>
            obtain ⟨_, _, ht⟩ := hs; rw [ht] at ha
            obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
          | notify =>
            obtain ⟨_, _, _, ht⟩ := hs; rw [ht] at ha
            obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
        | receive _ frame =>
          cases frame with
          | detector _ =>
            obtain ⟨_, _, ht⟩ := hs; rw [ht] at ha
            obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
          | notify =>
            obtain ⟨_, ht⟩ := hs; rw [ht] at ha
            have ha' : (localAt (r.stateAt m) i).announced = true := by
              by_cases c : (localAt (r.stateAt m) i).det.work.stopped = false ∧
                  (localAt (r.stateAt m) i).notified = false <;>
                simpa [c] using ha
            obtain ⟨j, jm, rest⟩ := ih ha'; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
        | internal _ b =>
          cases b with
          | false =>
            obtain ⟨_, _, ht⟩ := hs; rw [ht] at ha
            obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
          | true =>
            obtain ⟨_, _, ht⟩ := hs; rw [ht] at ha
            obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩
        | stop _ =>
          obtain ⟨_, _, ht⟩ := hs; rw [ht] at ha
          obtain ⟨j, jm, rest⟩ := ih ha; exact ⟨j, Nat.lt_succ_of_lt jm, rest⟩

private theorem not_stopped_of_no_stops {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root w)) (live : NoStops r) (m : Nat) (i : Node) :
    (localAt (r.stateAt m) i).det.work.stopped = false := by
  induction m with
  | zero =>
    have hi : localAt (r.stateAt 0) i = start G root i := run.1 (.inl i)
    rw [hi]; rfl
  | succ m ih =>
    cases ev : r.events.get? m with
    | none => simpa [Path.stateAt, ev] using ih
    | some pair =>
      rcases pair with ⟨a, t⟩
      have stEq : r.stateAt (m + 1) = t := by simp [Path.stateAt, ev]
      rw [stEq]
      have hstep := run.2 m a t ev
      by_cases part : (process G root w i).role a = .absent
      · rwa [notify_local_unchanged G root w hstep part]
      · have hs := notify_local_step G root w hstep part
        cases a with
        | invoke _ x => exact x.elim
        | stop j => exact (live m j t ev).elim
        | send _ frame =>
          cases frame with
          | notify => obtain ⟨_, _, _, ht⟩ := hs; rwa [ht]
          | detector f =>
            cases f with
            | work _ => obtain ⟨_, ⟨_, _, _, _, _, hd'⟩, ht⟩ := hs; simp [ht, hd', ih]
            | acknowledgment => obtain ⟨_, ⟨_, _, _, hd'⟩, ht⟩ := hs; simp [ht, hd', Detector.ackSent, ih]
        | receive _ frame =>
          cases frame with
          | notify =>
            obtain ⟨_, ht⟩ := hs
            rw [ht]
            split <;> exact ih
          | detector f =>
            cases f with
            | work _ =>
              obtain ⟨_, ⟨_, hd'⟩, ht⟩ := hs
              simp [ht, hd', Detector.workReceived, ih]
              split <;> simp [AsyncBellmanFord.relax, ih] <;> split <;> simp [ih]
            | acknowledgment =>
              obtain ⟨_, ⟨_, hd'⟩, ht⟩ := hs
              simp [ht, hd', Detector.ackReceived, ih]
        | internal _ b =>
          cases b with
          | false => obtain ⟨_, ⟨_, _, _, _, _, _, hd'⟩, ht⟩ := hs; simp [ht, hd', Detector.returnToParent, ih]
          | true => obtain ⟨_, ⟨_, _, _, _, _, hd'⟩, ht⟩ := hs; simp [ht, hd', ih]
        | respond _ _ => obtain ⟨_, _, _, _, _, ht⟩ := hs; rwa [ht]

/-- §15.4 Bellman–Ford with termination detection and non-root notification:
in every stop-free fair execution on a finite graph:
1. Root detects convergence at a unique earliest step `k`;
2. Every reachable node `i` (root AND every reachable non-root!) announces
   `.respond i d` **exactly once**, after `k`, with `d` equal to the exact
   shortest-path distance from `root` to `i`;
3. No unreachable node ever announces. -/
theorem fair_all_reachable_announce_exact_distance
    [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge]
    {r : Path (Config Node Edge) (Act Node Edge)}
    (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r) :
    ∃ k u, r.events.get? k = some (.internal root true, u) ∧
      (∀ i, (∃ c, WalkCost G w root i c) →
        ∃ j > k, ∃ d t, r.events.get? j = some (.respond i d, t) ∧
          WalkCost G w root i d ∧ (∀ c, WalkCost G w root i c → d ≤ c) ∧
          ∀ j' d' t', r.events.get? j' = some (.respond i d', t') → j' = j ∧ d' = d) ∧
      (∀ i, (¬ ∃ c, WalkCost G w root i c) →
        ∀ j d t, r.events.get? j ≠ some (.respond i d, t)) := by
  classical
  have exDet := root_detects_eventually G root w fair live
  let k := Nat.find exDet
  have hkEx : ∃ u, r.events.get? k = some (.internal root true, u) := Nat.find_spec exDet
  obtain ⟨u, hkEv⟩ := hkEx
  have beforeK : ∀ j < k, ∀ v, r.events.get? j ≠ some (.internal root true, v) :=
    fun j jk v hv => Nat.find_min exDet jk ⟨v, hv⟩
  have quietUpToK : ∀ j ≤ k, QuietNotify (r.stateAt j) :=
    fun j jk => quiet_notify_before_root_detect G root w fair.1 j (fun m mj v => beforeK m (mj.trans_le jk) v)
  -- Project the finite prefix `truncatePath r (k + 1)` to `Detector.network`.
  let pref := projectDetectorPath (truncatePath r (k + 1))
  have prefExec : pref.IsExecution (Detector.network G root w) := by
    refine ⟨?_, ?_⟩
    · intro c
      cases c with
      | inl i =>
        have hi : localAt r.start i = start G root i := fair.1.1 (.inl i)
        simp only [pref, projectDetectorPath, truncatePath, detectorState, PointToPoint.family,
          Detector.endpoints, Detector.process]
        exact congrArg Local.det hi
      | inr e =>
        have he : transit r.start e = [] := fair.1.1 (.inr e)
        simp only [pref, projectDetectorPath, truncatePath, detectorState, he, List.filterMap_nil,
          PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, SerialFIFO.channel, SerialFIFO.single]
    · intro j a t hit
      change ((if j < k + 1 then r.events.get? j else none).map
        (fun e => (detectorAct e.1, detectorState e.2))) = some (a, t) at hit
      by_cases jk : j < k + 1
      · rw [ite_eq_left jk] at hit
        cases h : r.events.get? j with
        | none => simp [h] at hit
        | some ev =>
          rcases ev with ⟨a', t'⟩
          simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
          obtain ⟨rfl, rfl⟩ := hit
          rw [projectDetectorPath_state, truncatePath_state r (Nat.le_of_lt jk)]
          exact quiet_step_projects_to_detector G root w (quietUpToK j (Nat.le_of_lt_succ jk)) (fair.1.2 j a' t' h)
      · rw [ite_eq_right jk] at hit; simp at hit
  have prefLive : Detector.NoStops pref := by
    intro j i t hit
    change ((if j < k + 1 then r.events.get? j else none).map
      (fun e => (detectorAct e.1, detectorState e.2))) = some (.stop i, t) at hit
    by_cases jk : j < k + 1
    · rw [ite_eq_left jk] at hit
      cases h : r.events.get? j with
      | none => simp [h] at hit
      | some ev =>
        rcases ev with ⟨a', t'⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        cases a' with
        | invoke _ x => exact x.elim
        | stop l => exact live j l t' h
        | send _ frame => cases frame <;> simp [detectorAct] at hit
        | receive _ frame => cases frame <;> simp [detectorAct] at hit
        | internal _ b => cases b <;> simp [detectorAct] at hit
        | respond _ _ => simp [detectorAct] at hit
    · rw [ite_eq_right jk] at hit; simp at hit
  have prefRep : pref.events.get? k = some (.respond root (), detectorState u) := by
    change ((if k < k + 1 then r.events.get? k else none).map
      (fun e => (detectorAct e.1, detectorState e.2))) = some (.respond root (), detectorState u)
    rw [ite_eq_left (Nat.lt_succ_self k), hkEv]
    rfl
  have ⟨_, noWorkPref⟩ := Detector.actual_report_no_work prefExec prefLive prefRep
  have ⟨_, distCorrectPref⟩ := Detector.actual_report_correct prefExec prefLive prefRep
  have prefStateK : pref.stateAt k = detectorState (r.stateAt k) := by
    rw [projectDetectorPath_state, truncatePath_state r (Nat.le_succ k)]
  rw [prefStateK] at noWorkPref distCorrectPref
  have noWorkK : NoWorkLeft G (r.stateAt k) := by
    intro e
    obtain ⟨hpend, htrans⟩ := noWorkPref e
    refine ⟨hpend, ?_⟩
    have hq := (quietUpToK k le_rfl).2 e
    -- Every element in `transit (r.stateAt k) e` is `.detector f`, so `countP isWorkFrame` matches `countP Detector.isWork`.
    have countEq : ∀ l : List Frame, Frame.notify ∉ l →
        l.countP isWorkFrame = (l.filterMap (fun | .detector f => some f | .notify => none)).countP Detector.isWork := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hd with
        | notify => exact (hl (List.mem_cons_self ..)).elim
        | detector f =>
          have htl : Frame.notify ∉ tl := fun m => hl (List.mem_cons_of_mem _ m)
          cases f <;> simp [List.countP_cons, isWorkFrame, Detector.isWork, ih htl]
    rw [countEq _ hq]
    exact htrans
  have frozen := no_work_and_distances_frozen G root w fair.1 noWorkK
  -- Every `.respond i d` occurs strictly after `k`.
  have respAfterK : ∀ j i d t, r.events.get? j = some (.respond i d, t) → k < j := by
    intro j i d t ev
    by_contra notLt
    have jk : j ≤ k := Nat.le_of_not_gt notLt
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    have hnot := hs.2.2.1
    rw [((quietUpToK j jk).1 i).1] at hnot
    cases hnot
  -- Uniqueness of `.respond` per node via `announced` latch.
  have respUnique : ∀ i j1 j2 d1 d2 t1 t2,
      r.events.get? j1 = some (.respond i d1, t1) →
      r.events.get? j2 = some (.respond i d2, t2) → j1 = j2 ∧ d1 = d2 := by
    have leCase : ∀ i j1 j2 d1 d2 t1 t2, j1 < j2 →
        r.events.get? j1 = some (.respond i d1, t1) →
        r.events.get? j2 = some (.respond i d2, t2) → False := by
      intro i j1 j2 d1 d2 t1 t2 lt ev1 ev2
      have hs1 := notify_local_step G root w (fair.1.2 j1 _ t1 ev1) (i := i)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have ann1 : (localAt (r.stateAt (j1 + 1)) i).announced = true := by
        have stEq : r.stateAt (j1 + 1) = t1 := by simp [Path.stateAt, ev1]
        rw [stEq, hs1.2.2.2.2.2]
      have ann2 := announced_persists G root w fair.1 lt ann1
      have hs2 := notify_local_step G root w (fair.1.2 j2 _ t2 ev2) (i := i)
        (by simp [process, PointToPoint.role, PointToPoint.control])
      have hfalse := hs2.2.2.2.1
      rw [ann2] at hfalse
      cases hfalse
    intro i j1 j2 d1 d2 t1 t2 ev1 ev2
    rcases lt_trichotomy j1 j2 with lt | rfl | gt
    · exact (leCase i j1 j2 d1 d2 t1 t2 lt ev1 ev2).elim
    · have eq := Option.some.inj (ev1.symm.trans ev2)
      exact ⟨rfl, (PointToPoint.Action.respond.inj (congrArg Prod.fst eq)).2⟩
    · exact (leCase i j2 j1 d2 d1 t2 t1 gt ev2 ev1).elim
  -- Every reachable node eventually becomes `notified = true`.
  have rootNotified : (localAt (r.stateAt (k + 1)) root).notified = true := by
    have stEq : r.stateAt (k + 1) = u := by simp [Path.stateAt, hkEv]
    have hs := notify_local_step G root w (fair.1.2 k _ u hkEv) (i := root)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    obtain ⟨_, _, hu⟩ := hs
    rw [stEq, hu]
  have notifyStep : ∀ {m : Nat} {u v : Node} (e : Edge), G.source e = u → G.target e = v →
      (localAt (r.stateAt m) u).notified = true →
      ∃ n, (localAt (r.stateAt n) v).notified = true := by
    intro m u v e src tgt hnU
    have sentNotify : ∃ s t, r.events.get? s = some (.send e .notify, t) := by
      rcases (notified_and_announced_invariants G root w fair.1 m).1 u hnU |>.2 e src with pend | ⟨s, _, t, ev⟩
      · rcases fair.2 ⟨.inl u, .inr (.inl ⟨e, src⟩)⟩ with occ | dis
        · obtain ⟨s, _, a, t, ev, mem⟩ := occ m
          cases a with
          | invoke _ x => exact x.elim
          | send e' frame =>
            cases frame with
            | detector f =>
              cases f <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
            | notify =>
              have eEq : e' = e := by
                by_cases h : G.source e' = u
                · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
                  exact mem
                · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
              subst e'
              exact ⟨s, t, ev⟩
          | internal _ b =>
            cases b <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
          | receive _ _ | respond _ _ | stop _ =>
            simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
        · obtain ⟨j, mj, off⟩ := dis m
          have hnJ := notified_persists G root w fair.1 mj hnU
          rcases (notified_and_announced_invariants G root w fair.1 j).1 u hnJ |>.2 e src with pendJ | ⟨s, _, t, ev⟩
          · exfalso
            apply off
            let t' : Config Node Edge := fun comp => match comp with
              | .inl x => if x = u then {localAt (r.stateAt j) u with notifyPending := Function.update (localAt (r.stateAt j) u).notifyPending e false} else localAt (r.stateAt j) x
              | .inr e' => if e' = e then transit (r.stateAt j) e ++ [.notify] else transit (r.stateAt j) e'
            refine ⟨.send e .notify, t', ?_, ?_, ?_⟩
            · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, src]
            · exact familyRole_ne_absent_of _ (.inl u)
                (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, src])
            · intro comp
              cases comp with
              | inl x =>
                by_cases xu : x = u
                · subst xu
                  have part : (process G root w x).role (.send e .notify) ≠ .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, src]
                  simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                  exact ⟨src, not_stopped_of_no_stops G root w fair.1 live j x, pendJ, rfl⟩
                · have npart : (process G root w x).role (.send e .notify) = .absent := by
                    simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src, Ne.symm xu]
                  simp [Participates, PointToPoint.family, endpoints, npart, t', xu, localAt]
              | inr e' =>
                by_cases ee : e' = e
                · subst e'
                  simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                    PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, transit, t']
                  rfl
                · have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.send e .notify) = .absent := by
                    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
                  simp [Participates, PointToPoint.family, npart, transit, t', ee]
          · exact ⟨s, t, ev⟩
      · exact ⟨s, t, ev⟩
    obtain ⟨s, t, sentEv⟩ := sentNotify
    obtain ⟨d, _, rx, recvEv, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints G root w) (processTasks G root w) r e fair sentEv
    have hs := notify_local_step G root w (fair.1.2 d _ rx recvEv) (i := v)
      (by simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt])
    obtain ⟨_, hrx⟩ := hs
    have stEq : r.stateAt (d + 1) = rx := by simp [Path.stateAt, recvEv]
    refine ⟨d + 1, ?_⟩
    rw [stEq, hrx]
    have nstop := not_stopped_of_no_stops G root w fair.1 live d v
    by_cases already : (localAt (r.stateAt d) v).notified = true
    · simp [nstop, already]
    · have hf : (localAt (r.stateAt d) v).notified = false := Bool.eq_false_iff.mpr already
      simp [nstop, hf]
  have reachNotified : ∀ i c, WalkCost G w root i c → ∃ m, (localAt (r.stateAt m) i).notified = true := by
    intro i c wc
    induction wc with
    | zero => exact ⟨k + 1, rootNotified⟩
    | @extend e c' _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact notifyStep e rfl rfl hm
  refine ⟨k, u, hkEv, ?_, ?_⟩
  · -- Reachable node `i` announces exact shortest distance once, after `k`.
    intro i ⟨c0, wc0⟩
    obtain ⟨m0, hn0⟩ := reachNotified i c0 wc0
    let m := max m0 (k + 1)
    have hnM := notified_persists G root w fair.1 (le_max_left m0 (k + 1)) hn0
    have mk : k ≤ m := (Nat.le_succ k).trans (le_max_right m0 (k + 1))
    -- Extract exact shortest distance `d` from `distCorrectPref i`.
    obtain ⟨noneIff, someSpec⟩ := distCorrectPref i
    have distSome : ∃ d, (localAt (r.stateAt k) i).det.work.distance = some d := by
      cases hd : (localAt (r.stateAt k) i).det.work.distance with
      | none => exact ((noneIff.mp hd) ⟨c0, wc0⟩).elim
      | some d => exact ⟨d, rfl⟩
    obtain ⟨d, hdK⟩ := distSome
    obtain ⟨wcD, minD⟩ := someSpec d hdK
    -- Show `.respond i _` occurs via weak fairness of `(.inl i, .inr (.inr ()))`.
    have hasResp : ∃ j d' t, r.events.get? j = some (.respond i d', t) := by
      rcases fair.2 ⟨.inl i, .inr (.inr ())⟩ with occ | dis
      · obtain ⟨j, _, a, t, ev, mem⟩ := occ m
        cases a with
        | invoke _ x => exact x.elim
        | respond l d' =>
          have li : l = i := by
            by_cases h : l = i
            · exact h
            · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, h] at mem
          subst li
          exact ⟨j, d', t, ev⟩
        | send _ frame =>
          cases frame with
          | notify => simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
          | detector f => cases f <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
        | internal _ b =>
          cases b <;> simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf, Detector.taskOf] at mem
        | receive _ _ | stop _ =>
          simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf] at mem
      · obtain ⟨j, mj, off⟩ := dis m
        by_cases annJ : (localAt (r.stateAt j) i).announced = true
        · obtain ⟨j', _, d', t, ev⟩ := announced_has_respond G root w fair.1 annJ
          exact ⟨j', d', t, ev⟩
        · exfalso
          apply off
          have annFalse : (localAt (r.stateAt j) i).announced = false := Bool.eq_false_iff.mpr annJ
          have hnJ := notified_persists G root w fair.1 mj hnM
          have hdJ : (localAt (r.stateAt j) i).det.work.distance = some d :=
            ((frozen j (mk.trans mj)).2 i).trans hdK
          let t' : Config Node Edge := fun comp => match comp with
            | .inl x => if x = i then {localAt (r.stateAt j) i with announced := true} else localAt (r.stateAt j) x
            | .inr e' => transit (r.stateAt j) e'
          refine ⟨.respond i d, t', ?_, ?_, ?_⟩
          · simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, processTasks, taskOf]
          · exact familyRole_ne_absent_of _ (.inl i)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
          · intro comp
            cases comp with
            | inl x =>
              by_cases xi : x = i
              · subst xi
                have part : (process G root w x).role (.respond x d) ≠ .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control]
                simp only [Participates, PointToPoint.family, endpoints, part, ↓reduceIte, t']
                exact ⟨rfl, not_stopped_of_no_stops G root w fair.1 live j x, hnJ, annFalse, hdJ, rfl⟩
              · have npart : (process G root w x).role (.respond i d) = .absent := by
                  simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm xi]
                simp [Participates, PointToPoint.family, endpoints, npart, t', xi, localAt]
            | inr e' =>
              have npart : (PointToPoint.fifo e' : Automaton (List Frame) (Act Node Edge)).role (.respond i d) = .absent := by
                simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
              simp [Participates, PointToPoint.family, npart, transit, t']
    obtain ⟨j, d', t, ev⟩ := hasResp
    have kj : k < j := respAfterK j i d' t ev
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    have hd'Eq : some d' = some d :=
      hs.2.2.2.2.1.symm.trans (((frozen j kj.le).2 i).trans hdK)
    have d'Eq : d' = d := Option.some.inj hd'Eq
    subst d'Eq
    exact ⟨j, kj, d', t, ev, wcD, minD, fun j' d'' t' ev' => respUnique i j' j d'' d' t' t ev' ev⟩
  · -- Unreachable node `i` never announces.
    intro i unreach j d t ev
    have hs := notify_local_step G root w (fair.1.2 j _ t ev) (i := i)
      (by simp [process, PointToPoint.role, PointToPoint.control])
    exact unreach ((notified_and_announced_invariants G root w fair.1 j).1 i hs.2.2.1).1


end

end DistributedAlgorithms.AsyncBellmanFord.Notify

