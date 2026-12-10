import DistributedAlgorithms.IOA.AsyncBroadcastAckElection

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

/-- Multiplexed physical frame carrying a root tag and an `AsyncBroadcastAck` packet. -/
abbrev SharedPacket (Node : Type) := Node × Packet

/-- Filter a shared physical FIFO queue to the logical stream of `root`. -/
def filterRoot {Node : Type} [DecidableEq Node] (root : Node) (q : List (SharedPacket Node)) :
    List Packet :=
  q.filterMap (fun (r, m) => if r = root then some m else none)

section FilterRoot

variable {Node : Type} [DecidableEq Node]

@[simp] theorem filterRoot_nil (root : Node) :
    filterRoot root ([] : List (SharedPacket Node)) = [] := rfl

theorem filterRoot_cons_eq (root : Node) (m : Packet) (tl : List (SharedPacket Node)) :
    filterRoot root ((root, m) :: tl) = m :: filterRoot root tl := by
  simp [filterRoot]

theorem filterRoot_cons_ne {r root : Node} (ne : r ≠ root) (m : Packet)
    (tl : List (SharedPacket Node)) :
    filterRoot root ((r, m) :: tl) = filterRoot root tl := by
  simp [filterRoot, ne]

theorem filterRoot_append_singleton_eq (root : Node) (q : List (SharedPacket Node)) (m : Packet) :
    filterRoot root (q ++ [(root, m)]) = filterRoot root q ++ [m] := by
  simp [filterRoot]

theorem filterRoot_append_singleton_ne {r root : Node} (ne : r ≠ root)
    (q : List (SharedPacket Node)) (m : Packet) :
    filterRoot root (q ++ [(r, m)]) = filterRoot root q := by
  simp [filterRoot, ne]

/-- Index of the first `(root, _)` frame in a shared physical FIFO `q`
whose `filterRoot root q` is nonempty. -/
private def firstRootIdx (root : Node) : List (SharedPacket Node) → Nat
  | [] => 0
  | (r, _) :: tl => if r = root then 0 else firstRootIdx root tl + 1

private theorem firstRootIdx_append (root : Node) (q : List (SharedPacket Node))
    (ne : filterRoot root q ≠ []) (x : SharedPacket Node) :
    firstRootIdx root (q ++ [x]) = firstRootIdx root q := by
  induction q with
  | nil => simp [filterRoot] at ne
  | cons hd tl ih =>
    rcases hd with ⟨r, m⟩
    by_cases eq : r = root
    · simp [firstRootIdx, eq]
    · simp only [List.cons_append, firstRootIdx, eq, ↓reduceIte]
      have neTl : filterRoot root tl ≠ [] := by
        simpa [filterRoot_cons_ne eq] using ne
      rw [ih neTl]

end FilterRoot

section SharedFIFO

variable {Node Edge : Type} [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable (G : Wiring Node Edge) (uid : Node → Nat)

/-- Per-process multiplexed state: one `Local Edge` instance per root. -/
abbrev SharedLocal (Node Edge : Type) := Node → Local Edge

/-- Physical point-to-point action over shared per-edge FIFO channels. -/
abbrev SharedAct (Node Edge : Type) :=
  PointToPoint.Action Node Edge (SharedPacket Node) Empty (Node × Nat) Empty

/-- Shared physical network state: each node holds a per-root local state and
each directed edge `e : Edge` holds a SINGLE physical FIFO of tagged frames. -/
abbrev SharedConfig (Node Edge : Type) :=
  PointToPoint.NetworkState (fun _ : Node => SharedLocal Node Edge) Edge (SharedPacket Node)

/-- Typed view of the shared physical FIFO queue on edge `e`. -/
def sharedQueue (s : SharedConfig Node Edge) (e : Edge) : List (SharedPacket Node) := s (.inr e)

/-- Endpoint automaton at node `i` multiplexing all per-root `AsyncBroadcastAck`
instances onto one shared physical point-to-point interface. -/
def sharedProcess (i : Node) : Automaton (SharedLocal Node Edge) (SharedAct Node Edge) where
  role := PointToPoint.role G.toTopology (.inl i)
  initial s := ∀ root, (process G root (uid root) (uid i) i).initial (s root)
  step s a t := match a with
    | .invoke _ x | .internal _ x => x.elim
    | .send e (root, m) =>
        (process G root (uid root) (uid i) i).step (s root) (.send e m) (t root) ∧
        ∀ r, r ≠ root → t r = s r
    | .receive e (root, m) =>
        (process G root (uid root) (uid i) i).step (s root) (.receive e m) (t root) ∧
        ∀ r, r ≠ root → t r = s r
    | .respond j (root, y) =>
        (process G root (uid root) (uid i) i).step (s root) (.respond j y) (t root) ∧
        ∀ r, r ≠ root → t r = s r
    | .stop j =>
        ∀ root, (process G root (uid root) (uid i) i).step (s root) (.stop j) (t root)
  initialized := by
    choose init hinit using fun root => (process G root (uid root) (uid i) i).initialized
    exact ⟨init, hinit⟩
  step_labeled := by
    intro s a t step
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | send e p =>
      rcases p with ⟨root, m⟩
      have h := (process G root (uid root) (uid i) i).step_labeled step.1
      simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using h
    | receive e p =>
      rcases p with ⟨root, m⟩
      have h := (process G root (uid root) (uid i) i).step_labeled step.1
      simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using h
    | respond j p =>
      rcases p with ⟨root, y⟩
      have h := (process G root (uid root) (uid i) i).step_labeled step.1
      simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using h
    | stop j =>
      have h := (process G i (uid i) (uid i) i).step_labeled (step i)
      simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using h
  input_enabled := by
    intro s a en
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond | send =>
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at en
      split at en <;> contradiction
    | stop j =>
      have enRoot (root : Node) : (process G root (uid root) (uid i) i).role (.stop j) = .input := by
        simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using en
      choose t ht using fun root =>
        (process G root (uid root) (uid i) i).input_enabled (s root) (.stop j) (enRoot root)
      exact ⟨t, ht⟩
    | receive e p =>
      rcases p with ⟨root, m⟩
      have enRoot : (process G root (uid root) (uid i) i).role (.receive e m) = .input := by
        simpa [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener] using en
      obtain ⟨u, hu⟩ :=
        (process G root (uid root) (uid i) i).input_enabled (s root) (.receive e m) enRoot
      refine ⟨fun r => if r = root then u else s r, ?_, ?_⟩
      · simpa using hu
      · intro r ne
        simp [ne]

def sharedEndpoints :
    PointToPoint.Endpoints G.toTopology (fun _ => SharedLocal Node Edge)
      (SharedPacket Node) Empty (Node × Nat) Empty :=
  ⟨fun i => sharedProcess G uid i, fun _ _ => rfl⟩

/-- Shared physical FIFO point-to-point network for unknown-diameter general
leader election: one physical FIFO per directed edge `e : Edge`. -/
noncomputable abbrev sharedNetwork :
    Automaton (SharedConfig Node Edge) (SharedAct Node Edge) :=
  PointToPoint.network (sharedEndpoints G uid)

def sharedProcessTasks [Countable Node] [Countable Edge] (i : Node) :
    TaskPartition (sharedProcess G uid i) where
  Task := Node × (({e : Edge // G.source e = i} × Fin 3) ⊕ Unit)
  member c a := match a with
    | .send e (root, m) =>
        c.1 = root ∧ ∃ port : {e : Edge // G.source e = i}, c.2 = .inl (port, sendKind m) ∧ e = port.val
    | .respond j (root, _) => c.1 = root ∧ c.2 = .inr () ∧ j = i
    | _ => False
  nonempty := by
    rintro ⟨root, c⟩
    cases c with
    | inl pk =>
      rcases pk with ⟨port, kind⟩
      exact ⟨.send port.val (root, kindSample kind), rfl, port, by rw [sendKind_sample], rfl⟩
    | inr u =>
      cases u
      exact ⟨.respond i (root, 0), rfl, rfl, rfl⟩
  covers a := by
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | stop | receive =>
      simp [LocallyControlled, sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
      split <;> simp
    | send e p =>
      rcases p with ⟨root, m⟩
      have localIff : LocallyControlled (sharedProcess G uid i) (.send e (root, m)) ↔ G.source e = i := by
        by_cases here : G.source e = i <;>
          simp [LocallyControlled, sharedProcess, PointToPoint.role, PointToPoint.control,
            PointToPoint.listener, here]
      rw [localIff]
      constructor
      · intro here
        exact ⟨(root, .inl (⟨e, here⟩, sendKind m)), rfl, ⟨e, here⟩, rfl, rfl⟩
      · rintro ⟨_, _, port, _, rfl⟩
        exact port.property
    | respond j p =>
      rcases p with ⟨root, y⟩
      by_cases here : j = i
      · subst here
        simp [LocallyControlled, sharedProcess, PointToPoint.role, PointToPoint.control]
      · simp [LocallyControlled, sharedProcess, PointToPoint.role, PointToPoint.control,
          PointToPoint.listener, here]
  disjoint := by
    rintro ⟨r1, c1⟩ ⟨r2, c2⟩ a h1 h2
    cases a with
    | send e p =>
      rcases p with ⟨root, m⟩
      obtain ⟨r1Eq, p1, c1Eq, e1⟩ := h1
      obtain ⟨r2Eq, p2, c2Eq, e2⟩ := h2
      have pEq : p1 = p2 := Subtype.ext (e1.symm.trans e2)
      subst pEq
      exact Prod.ext (r1Eq.trans r2Eq.symm) (c1Eq.trans c2Eq.symm)
    | respond j p =>
      rcases p with ⟨root, y⟩
      obtain ⟨r1Eq, c1Eq, _⟩ := h1
      obtain ⟨r2Eq, c2Eq, _⟩ := h2
      exact Prod.ext (r1Eq.trans r2Eq.symm) (c1Eq.trans c2Eq.symm)
    | invoke | internal | stop | receive => exact h1.elim

abbrev sharedTasks [Countable Node] [Countable Edge] [Nonempty Node] :
    TaskPartition (sharedNetwork G uid) :=
  PointToPoint.tasks (sharedEndpoints G uid) (sharedProcessTasks G uid)

/-- State projection from the shared physical FIFO network to `electionNetwork`. -/
def projectState (s : SharedConfig Node Edge) : TaggedState Node Edge :=
  fun root c => match c with
    | .inl i => s (.inl i) root
    | .inr e => filterRoot root (sharedQueue s e)

/-- Action projection for non-stop shared physical actions. -/
noncomputable def projectAct [Nonempty Node] : SharedAct Node Edge → TaggedAction Node Edge
  | .invoke _ x | .internal _ x => x.elim
  | .send e (root, m) => (root, .send e m)
  | .receive e (root, m) => (root, .receive e m)
  | .respond j (root, y) => (root, .respond j y)
  | .stop j => (Classical.arbitrary Node, .stop j)

def NoSharedStops (ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)) : Prop :=
  ∀ k i t, ρ.events.get? k ≠ some (.stop i, t)

def sharedElects (i : Node) (a : SharedAct Node Edge) : Prop :=
  a = .respond i (i, uid i)

/-- Project a shared physical execution path to an `electionNetwork` path. -/
noncomputable def projectPath [Nonempty Node]
    (ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)) :
    Path (TaggedState Node Edge) (TaggedAction Node Edge) :=
  ⟨projectState ρ.start,
    ⟨fun k => (ρ.events.get? k).map (fun ev => (projectAct ev.1, projectState ev.2)),
      fun lt present => by
        simp only [Option.isSome_map] at present ⊢
        exact ρ.events.noHoles lt present⟩⟩

omit [Fintype Node] [DecidableEq Edge] [Fintype Edge] in
theorem projectPath_state [Nonempty Node]
    (ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)) (k : Nat) :
    (projectPath ρ).stateAt k = projectState (ρ.stateAt k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : ρ.events.get? k with
    | none => simpa [Path.stateAt, projectPath, h] using ih
    | some ev => simp [Path.stateAt, projectPath, h]

omit [Fintype Node] [DecidableEq Edge] [Fintype Edge] in
theorem projectPath_event [Nonempty Node]
    (ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)) {k a t}
    (ev : ρ.events.get? k = some (a, t)) :
    (projectPath ρ).events.get? k = some (projectAct a, projectState t) := by
  change (ρ.events.get? k).map (fun e => (projectAct e.1, projectState e.2)) = _
  rw [ev]
  rfl

private theorem familyRole_ne_absent_of {ι α : Type} {S : ι → Type} (f : ∀ i, Automaton (S i) α)
    {a : α} (i : ι) (h : (f i).role a ≠ .absent) : familyRole f a ≠ .absent :=
  fun habs => h ((familyRole_absent_iff f a).mp habs i)

omit [Fintype Node] in
private theorem shared_fifo_send_eq {s t : SharedConfig Node Edge} {e : Edge} {p : SharedPacket Node}
    (step : (sharedNetwork G uid).step s (.send e p) t) :
    sharedQueue t e = sharedQueue s e ++ [p] := by
  have me := step.2 (.inr e)
  have part : (PointToPoint.fifo e : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role (.send e p) ≠ .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
  have h : ∃ a b, p = (a, b) ∧ sharedQueue t e = sharedQueue s e ++ [(a, b)] := by
    simpa [sharedQueue, Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
      PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part] using me
  obtain ⟨a, b, rfl, hq⟩ := h
  exact hq

omit [Fintype Node] in
private theorem shared_fifo_receive_eq {s t : SharedConfig Node Edge} {e : Edge} {p : SharedPacket Node}
    (step : (sharedNetwork G uid).step s (.receive e p) t) :
    sharedQueue s e = p :: sharedQueue t e := by
  have me := step.2 (.inr e)
  have part : (PointToPoint.fifo e : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role (.receive e p) ≠ .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
  have h : ∃ a b, p = (a, b) ∧ sharedQueue s e = (a, b) :: sharedQueue t e := by
    simpa [sharedQueue, Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
      PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part] using me
  obtain ⟨a, b, rfl, hq⟩ := h
  exact hq

omit [Fintype Node] in
private theorem shared_fifo_unchanged {s t : SharedConfig Node Edge} {e : Edge} {a : SharedAct Node Edge}
    (step : (sharedNetwork G uid).step s a t)
    (notSend : ∀ p, a ≠ .send e p) (notRecv : ∀ p, a ≠ .receive e p) :
    sharedQueue t e = sharedQueue s e := by
  have me := step.2 (.inr e)
  have npart : (PointToPoint.fifo e : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role a = .absent := by
    cases a with
    | invoke _ x | internal _ x => exact x.elim
    | respond _ _ | stop _ => simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
    | send e' p =>
      have ne : e' ≠ e := fun h => notSend p (h ▸ rfl)
      simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, ne]
    | receive e' p =>
      have ne : e' ≠ e := fun h => notRecv p (h ▸ rfl)
      simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, ne]
  have h : t (.inr e) = s (.inr e) := by
    simpa [Participates, PointToPoint.family, npart] using me
  exact h

omit [Fintype Node] in
private theorem shared_step_projects [Nonempty Node]
    {s t : SharedConfig Node Edge} {a : SharedAct Node Edge}
    (notStop : ∀ i, a ≠ .stop i)
    (step : (sharedNetwork G uid).step s a t) :
    (electionNetwork G uid).step (projectState s) (projectAct a) (projectState t) := by
  have moves := step.2
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop i => exact (notStop i rfl).elim
  | send e p =>
    rcases p with ⟨root, m⟩
    dsimp only [projectAct]
    have netActive : (network G root (uid root) uid).role (.send e m) ≠ .absent :=
      familyRole_ne_absent_of _ (.inl (G.source e))
        (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
    refine ⟨familyRole_ne_absent_of (instanceAt G uid) root (by simpa [instanceAt] using netActive), ?_⟩
    intro r
    by_cases eq : r = root
    · subst eq
      have instActive : (instanceAt G uid r).role (r, .send e m) ≠ .absent := by
        simpa [instanceAt] using netActive
      simp only [Participates, instActive, ↓reduceIte]
      refine ⟨rfl, netActive, ?_⟩
      intro c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases src : G.source e = i
        · have part : (sharedProcess G uid i).role (.send e (r, m)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, src]
          have hstep : (sharedProcess G uid i).step (s (.inl i)) (.send e (r, m)) (t (.inl i)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          have part' : (process G r (uid r) (uid i) i).role (.send e m) ≠ .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, src]
          simpa [Participates, PointToPoint.family, endpoints, part', projectState] using hstep.1
        · have npart : (sharedProcess G uid i).role (.send e (r, m)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart] using mi
          have npart' : (process G r (uid r) (uid i) i).role (.send e m) = .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src]
          simp only [Participates, PointToPoint.family, endpoints, npart', ↓reduceIte, projectState]
          exact congrFun heq r
      | inr e' =>
        by_cases eEq : e' = e
        · subst e'
          have hq := shared_fifo_send_eq G uid step
          have part' : (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge)).role (.send e m) ≠ .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
          simpa [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
            PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part', projectState, hq]
            using filterRoot_append_singleton_eq r (sharedQueue s e) m
        · have hq := shared_fifo_unchanged G uid step
            (fun _ h => eEq (PointToPoint.Action.send.inj h).1.symm) (fun _ h => by cases h)
          have npart' : (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge)).role (.send e m) = .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm eEq]
          simp only [Participates, PointToPoint.family, npart', ↓reduceIte, projectState, hq]
          rfl
    · have npart : (instanceAt G uid r).role (root, .send e m) = .absent := by
        simp [instanceAt, Ne.symm eq]
      simp only [Participates, npart, ↓reduceIte]
      funext c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases src : G.source e = i
        · have part : (sharedProcess G uid i).role (.send e (root, m)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, src]
          have hstep : (sharedProcess G uid i).step (s (.inl i)) (.send e (root, m)) (t (.inl i)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          exact hstep.2 r eq
        · have npart' : (sharedProcess G uid i).role (.send e (root, m)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart'] using mi
          exact congrFun heq r
      | inr e' =>
        by_cases eEq : e' = e
        · subst e'
          have hq := shared_fifo_send_eq G uid step
          simp only [projectState, hq]
          exact filterRoot_append_singleton_ne (Ne.symm eq) (sharedQueue s e) m
        · have hq := shared_fifo_unchanged G uid step
            (fun _ h => eEq (PointToPoint.Action.send.inj h).1.symm) (fun _ h => by cases h)
          simp only [projectState, hq]
          rfl
  | receive e p =>
    rcases p with ⟨root, m⟩
    dsimp only [projectAct]
    have netActive : (network G root (uid root) uid).role (.receive e m) ≠ .absent :=
      familyRole_ne_absent_of _ (.inr e)
        (by simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single])
    refine ⟨familyRole_ne_absent_of (instanceAt G uid) root (by simpa [instanceAt] using netActive), ?_⟩
    intro r
    by_cases eq : r = root
    · subst eq
      have instActive : (instanceAt G uid r).role (r, .receive e m) ≠ .absent := by
        simpa [instanceAt] using netActive
      simp only [Participates, instActive, ↓reduceIte]
      refine ⟨rfl, netActive, ?_⟩
      intro c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases tgt : G.target e = i
        · have part : (sharedProcess G uid i).role (.receive e (r, m)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          have hstep : (sharedProcess G uid i).step (s (.inl i)) (.receive e (r, m)) (t (.inl i)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          have part' : (process G r (uid r) (uid i) i).role (.receive e m) ≠ .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          simpa [Participates, PointToPoint.family, endpoints, part', projectState] using hstep.1
        · have npart : (sharedProcess G uid i).role (.receive e (r, m)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart] using mi
          have npart' : (process G r (uid r) (uid i) i).role (.receive e m) = .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          simp only [Participates, PointToPoint.family, endpoints, npart', ↓reduceIte, projectState]
          exact congrFun heq r
      | inr e' =>
        by_cases eEq : e' = e
        · subst e'
          have hq := shared_fifo_receive_eq G uid step
          have part' : (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge)).role (.receive e m) ≠ .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
          simpa [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
            PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, part', projectState, hq]
            using filterRoot_cons_eq r m (sharedQueue t e)
        · have hq := shared_fifo_unchanged G uid step
            (fun _ h => by cases h) (fun _ h => eEq (PointToPoint.Action.receive.inj h).1.symm)
          have npart' : (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge)).role (.receive e m) = .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm eEq]
          simp only [Participates, PointToPoint.family, npart', ↓reduceIte, projectState, hq]
          rfl
    · have npart : (instanceAt G uid r).role (root, .receive e m) = .absent := by
        simp [instanceAt, Ne.symm eq]
      simp only [Participates, npart, ↓reduceIte]
      funext c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases tgt : G.target e = i
        · have part : (sharedProcess G uid i).role (.receive e (root, m)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          have hstep : (sharedProcess G uid i).step (s (.inl i)) (.receive e (root, m)) (t (.inl i)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          exact hstep.2 r eq
        · have npart' : (sharedProcess G uid i).role (.receive e (root, m)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, tgt]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart'] using mi
          exact congrFun heq r
      | inr e' =>
        by_cases eEq : e' = e
        · subst e'
          have hq := shared_fifo_receive_eq G uid step
          simp only [projectState, hq]
          exact (filterRoot_cons_ne (Ne.symm eq) m (sharedQueue t e)).symm
        · have hq := shared_fifo_unchanged G uid step
            (fun _ h => by cases h) (fun _ h => eEq (PointToPoint.Action.receive.inj h).1.symm)
          simp only [projectState, hq]
          rfl
  | respond j p =>
    rcases p with ⟨root, y⟩
    dsimp only [projectAct]
    have netActive : (network G root (uid root) uid).role (.respond j y) ≠ .absent :=
      familyRole_ne_absent_of _ (.inl j)
        (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
    refine ⟨familyRole_ne_absent_of (instanceAt G uid) root (by simpa [instanceAt] using netActive), ?_⟩
    intro r
    by_cases eq : r = root
    · subst eq
      have instActive : (instanceAt G uid r).role (r, .respond j y) ≠ .absent := by
        simpa [instanceAt] using netActive
      simp only [Participates, instActive, ↓reduceIte]
      refine ⟨rfl, netActive, ?_⟩
      intro c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases iEq : j = i
        · subst iEq
          have part : (sharedProcess G uid j).role (.respond j (r, y)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control]
          have hstep : (sharedProcess G uid j).step (s (.inl j)) (.respond j (r, y)) (t (.inl j)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          have part' : (process G r (uid r) (uid j) j).role (.respond j y) ≠ .absent := by
            simp [process, PointToPoint.role, PointToPoint.control]
          simpa [Participates, PointToPoint.family, endpoints, part', projectState] using hstep.1
        · have npart : (sharedProcess G uid i).role (.respond j (r, y)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, iEq]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart] using mi
          have npart' : (process G r (uid r) (uid i) i).role (.respond j y) = .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, PointToPoint.listener, iEq]
          simp only [Participates, PointToPoint.family, endpoints, npart', ↓reduceIte, projectState]
          exact congrFun heq r
      | inr e' =>
        have hq := shared_fifo_unchanged G uid (e := e') step (fun _ h => by cases h) (fun _ h => by cases h)
        have npart' : (PointToPoint.fifo e' : Automaton (List Packet) (Act Node Edge)).role (.respond j y) = .absent := by
          simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
        simp only [Participates, PointToPoint.family, npart', ↓reduceIte, projectState, hq]
        rfl
    · have npart : (instanceAt G uid r).role (root, .respond j y) = .absent := by
        simp [instanceAt, Ne.symm eq]
      simp only [Participates, npart, ↓reduceIte]
      funext c
      cases c with
      | inl i =>
        have mi := moves (.inl i)
        by_cases iEq : j = i
        · subst iEq
          have part : (sharedProcess G uid j).role (.respond j (root, y)) ≠ .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control]
          have hstep : (sharedProcess G uid j).step (s (.inl j)) (.respond j (root, y)) (t (.inl j)) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, part] using mi
          exact hstep.2 r eq
        · have npart' : (sharedProcess G uid i).role (.respond j (root, y)) = .absent := by
            simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, iEq]
          have heq : t (.inl i) = s (.inl i) := by
            simpa [Participates, PointToPoint.family, sharedEndpoints, npart'] using mi
          exact congrFun heq r
      | inr e' =>
        have hq := shared_fifo_unchanged G uid (e := e') step (fun _ h => by cases h) (fun _ h => by cases h)
        simp only [projectState, hq]
        rfl

/-- Every stop-free fair execution of the shared physical FIFO network projects
to a stop-free fair execution of `electionNetwork`. -/
theorem shared_fair_projects [Countable Node] [Countable Edge] [Nonempty Node]
    {ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)}
    (fair : ρ.IsFairExecution (sharedTasks G uid))
    (live : NoSharedStops ρ) :
    (projectPath ρ).IsFairExecution (electionTasks G uid) ∧ NoTaggedStops (projectPath ρ) := by
  have isExec : (projectPath ρ).IsExecution (electionNetwork G uid) := by
    refine ⟨?_, ?_⟩
    · intro root c
      cases c with
      | inl i => exact fair.1.1 (.inl i) root
      | inr e =>
        have hnil : sharedQueue ρ.start e = [] := fair.1.1 (.inr e)
        simp [projectPath, projectState, hnil, PointToPoint.family, PointToPoint.fifo,
          LabeledFIFO.channel, SerialFIFO.channel, SerialFIFO.single]
    · intro k a t hit
      change (ρ.events.get? k).map (fun e => (projectAct e.1, projectState e.2)) = some (a, t) at hit
      cases h : ρ.events.get? k with
      | none => simp [h] at hit
      | some ev =>
        rcases ev with ⟨a', t'⟩
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        rw [projectPath_state]
        exact shared_step_projects G uid (fun i eq => live k i t' (eq ▸ h)) (fair.1.2 k a' t' h)
  have noStops : NoTaggedStops (projectPath ρ) := by
    intro k tag i t hit
    change (ρ.events.get? k).map (fun e => (projectAct e.1, projectState e.2)) = some ((tag, .stop i), t) at hit
    cases h : ρ.events.get? k with
    | none => simp [h] at hit
    | some ev =>
      rcases ev with ⟨a', t'⟩
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
      cases a' with
      | invoke _ x | internal _ x => exact x.elim
      | stop j => exact live k j t' h
      | send _ p => rcases p with ⟨r, m⟩; simp [projectAct] at hit
      | receive _ p => rcases p with ⟨r, m⟩; simp [projectAct] at hit
      | respond _ p => rcases p with ⟨r, y⟩; simp [projectAct] at hit
  refine ⟨⟨isExec, ?_⟩, noStops⟩
  rintro ⟨root, c, job⟩
  cases c with
  | inl i =>
    rcases fair.2 ⟨.inl i, (root, job)⟩ with occurs | disabled
    · left
      intro k
      obtain ⟨j, jk, a, t, ev, mem⟩ := occurs k
      refine ⟨j, jk, projectAct a, projectState t, projectPath_event ρ ev, ?_⟩
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop _ => simp [sharedTasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, sharedProcessTasks] at mem
      | receive _ _ => simp [sharedTasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, sharedProcessTasks] at mem
      | send e p =>
        rcases p with ⟨r, m⟩
        obtain ⟨rfl, port, cEq, eEq⟩ := mem
        exact ⟨rfl, port, cEq, eEq⟩
      | respond l p =>
        rcases p with ⟨r, y⟩
        obtain ⟨rfl, cEq, lEq⟩ := mem
        exact ⟨rfl, cEq, lEq⟩
    · right
      intro k
      obtain ⟨j, jk, off⟩ := disabled k
      refine ⟨j, jk, ?_⟩
      rintro ⟨⟨r, a⟩, t, ⟨rEq, mem⟩, step⟩
      have rflR : r = root := rEq
      subst rflR
      apply off
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop _ | receive _ _ => simp [familyTaskPartition, instanceTasks, tasks, PointToPoint.tasks, PointToPoint.localTasks, processTasks] at mem
      | send e m =>
        obtain ⟨port, cEq, eEq⟩ := mem
        have src : G.source e = i := eEq ▸ port.property
        have hstepI : (process G r (uid r) (uid i) i).step (ρ.stateAt j (.inl i) r) (.send e m) (t r (.inl i)) := by
          have m1 := step.2 r
          have partR : (instanceAt G uid r).role (r, .send e m) ≠ .absent := by
            simp only [instanceAt, ↓reduceIte]
            exact familyRole_ne_absent_of _ (.inl i)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, src])
          have sR : (network G r (uid r) uid).step (projectState (ρ.stateAt j) r) (.send e m) (t r) := by
            rw [projectPath_state] at m1
            exact (by simpa [Participates, partR] using m1 : (instanceAt G uid r).step _ _ _).2
          have partI : (process G r (uid r) (uid i) i).role (.send e m) ≠ .absent := by
            simp [process, PointToPoint.role, PointToPoint.control, src]
          simpa [Participates, PointToPoint.family, endpoints, partI, projectState] using sR.2 (.inl i)
        let t' : SharedConfig Node Edge := fun comp => match comp with
          | .inl v => if v = i then fun r' => if r' = r then t r (.inl i) else ρ.stateAt j (.inl i) r' else ρ.stateAt j (.inl v)
          | .inr e' => if e' = e then sharedQueue (ρ.stateAt j) e ++ [(r, m)] else sharedQueue (ρ.stateAt j) e'
        refine ⟨.send e (r, m), t', ⟨rfl, port, cEq, eEq⟩, ?_, ?_⟩
        · exact familyRole_ne_absent_of _ (.inl i)
            (by simp [PointToPoint.family, sharedEndpoints, sharedProcess, PointToPoint.role, PointToPoint.control, src])
        · intro comp
          cases comp with
          | inl v =>
            by_cases vi : v = i
            · subst vi
              have part : (sharedProcess G uid v).role (.send e (r, m)) ≠ .absent := by
                simp [sharedProcess, PointToPoint.role, PointToPoint.control, src]
              simp only [Participates, PointToPoint.family, sharedEndpoints, part, ↓reduceIte, t']
              refine ⟨by simpa using hstepI, fun r' ne => by simp [ne]⟩
            · have npart : (sharedProcess G uid v).role (.send e (r, m)) = .absent := by
                simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, src, Ne.symm vi]
              simp [Participates, PointToPoint.family, sharedEndpoints, npart, t', vi]
          | inr e' =>
            by_cases ee : e' = e
            · subst e'
              simp [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, sharedQueue, t']
            · have npart : (PointToPoint.fifo e' : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role (.send e (r, m)) = .absent := by
                simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
              simp [Participates, PointToPoint.family, npart, sharedQueue, t', ee]
      | respond l y =>
        obtain ⟨cEq, lEq⟩ := mem
        subst l
        have hstepI : (process G r (uid r) (uid i) i).step (ρ.stateAt j (.inl i) r) (.respond i y) (t r (.inl i)) := by
          have m1 := step.2 r
          have partR : (instanceAt G uid r).role (r, .respond i y) ≠ .absent := by
            simp only [instanceAt, ↓reduceIte]
            exact familyRole_ne_absent_of _ (.inl i)
              (by simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control])
          have sR : (network G r (uid r) uid).step (projectState (ρ.stateAt j) r) (.respond i y) (t r) := by
            rw [projectPath_state] at m1
            exact (by simpa [Participates, partR] using m1 : (instanceAt G uid r).step _ _ _).2
          have partI : (process G r (uid r) (uid i) i).role (.respond i y) ≠ .absent := by
            simp [process, PointToPoint.role, PointToPoint.control]
          simpa [Participates, PointToPoint.family, endpoints, partI, projectState] using sR.2 (.inl i)
        let t' : SharedConfig Node Edge := fun comp => match comp with
          | .inl v => if v = i then fun r' => if r' = r then t r (.inl i) else ρ.stateAt j (.inl i) r' else ρ.stateAt j (.inl v)
          | .inr e' => ρ.stateAt j (.inr e')
        refine ⟨.respond i (r, y), t', ⟨rfl, cEq, rfl⟩, ?_, ?_⟩
        · exact familyRole_ne_absent_of _ (.inl i)
            (by simp [PointToPoint.family, sharedEndpoints, sharedProcess, PointToPoint.role, PointToPoint.control])
        · intro comp
          cases comp with
          | inl v =>
            by_cases vi : v = i
            · subst v
              have part : (sharedProcess G uid i).role (.respond i (r, y)) ≠ .absent := by
                simp [sharedProcess, PointToPoint.role, PointToPoint.control]
              simp only [Participates, PointToPoint.family, sharedEndpoints, part, ↓reduceIte, t']
              refine ⟨by simpa using hstepI, fun r' ne => by simp [ne]⟩
            · have npart : (sharedProcess G uid v).role (.respond i (r, y)) = .absent := by
                simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm vi]
              simp [Participates, PointToPoint.family, sharedEndpoints, npart, t', vi]
          | inr e' =>
            have npart : (PointToPoint.fifo e' : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role (.respond i (r, y)) = .absent := by
              simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port]
            simp [Participates, PointToPoint.family, npart, t']
  | inr e =>
    by_cases infDisabled : ∀ k, ∃ j ≥ k, ¬ ∃ a t,
        (electionTasks G uid).member ⟨root, .inr e, job⟩ a ∧
        (electionNetwork G uid).step ((projectPath ρ).stateAt j) a t
    · exact Or.inr infDisabled
    · left
      push Not at infDisabled
      obtain ⟨k0, alwaysEn⟩ := infDisabled
      have nonemptyFrom (j : Nat) (hj : k0 ≤ j) : filterRoot root (sharedQueue (ρ.stateAt j) e) ≠ [] := by
        obtain ⟨⟨r, a⟩, t, ⟨rEq, mem⟩, step⟩ := alwaysEn j hj
        have rflR : r = root := rEq
        subst rflR
        obtain ⟨m, hdec⟩ := mem
        cases a with
        | receive e' m' =>
          have eEq : e' = e := by
            by_cases eq : e' = e
            · exact eq
            · simp [PointToPoint.port, eq] at hdec
          subst e'
          have m1 := step.2 r
          have partR : (instanceAt G uid r).role (r, .receive e m') ≠ .absent := by
            simp only [instanceAt, ↓reduceIte]
            exact familyRole_ne_absent_of _ (.inr e)
              (by simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single])
          have sR : (network G r (uid r) uid).step (projectState (ρ.stateAt j) r) (.receive e m') (t r) := by
            rw [projectPath_state] at m1
            exact (by simpa [Participates, partR] using m1 : (instanceAt G uid r).step _ _ _).2
          have partE : (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge)).role (.receive e m') ≠ .absent := by
            simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single]
          have hq : filterRoot r (sharedQueue (ρ.stateAt j) e) = m' :: t r (.inr e) := by
            simpa [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
              PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, partE, projectState] using sR.2 (.inr e)
          rw [hq]
          simp
        | invoke _ x | internal _ x => exact x.elim
        | send _ _ | respond _ _ | stop _ => simp [PointToPoint.port] at hdec
      have physOccurs : ∀ k, ∃ j ≥ k, ∃ p t, ρ.events.get? j = some (.receive e p, t) := by
        rcases fair.2 ⟨.inr e, ()⟩ with occ | dis
        · intro k
          obtain ⟨j, jk, a, t, ev, mem⟩ := occ k
          obtain ⟨p, hdec⟩ := mem
          cases a with
          | receive e' p' =>
            have eEq : e' = e := by
              by_cases eq : e' = e
              · exact eq
              · simp [PointToPoint.port, eq] at hdec
            subst e'
            exact ⟨j, jk, p', t, ev⟩
          | invoke _ x | internal _ x => exact x.elim
          | send _ _ | respond _ _ | stop _ => simp [PointToPoint.port] at hdec
        · exfalso
          obtain ⟨j, hj, off⟩ := dis k0
          have qNe : sharedQueue (ρ.stateAt j) e ≠ [] := by
            intro hnil
            exact nonemptyFrom j hj (by simp [hnil])
          cases hq : sharedQueue (ρ.stateAt j) e with
          | nil => exact qNe hq
          | cons hd tl =>
            have enRecv : (sharedProcess G uid (G.target e)).role (.receive e hd) = .input := by
              simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
            obtain ⟨u, hu⟩ := (sharedProcess G uid (G.target e)).input_enabled (ρ.stateAt j (.inl (G.target e))) (.receive e hd) enRecv
            let t' : SharedConfig Node Edge := fun comp => match comp with
              | .inl v => if v = G.target e then u else ρ.stateAt j (.inl v)
              | .inr e' => if e' = e then tl else sharedQueue (ρ.stateAt j) e'
            apply off
            refine ⟨.receive e hd, t', ⟨hd, by simp [PointToPoint.port]⟩, ?_, ?_⟩
            · exact familyRole_ne_absent_of _ (.inr e)
                (by simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.channel, SerialFIFO.single])
            · intro comp
              cases comp with
              | inl v =>
                by_cases vt : v = G.target e
                · subst vt
                  have part : (sharedProcess G uid (G.target e)).role (.receive e hd) ≠ .absent := by
                    simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener]
                  simpa [Participates, PointToPoint.family, sharedEndpoints, part, t'] using hu
                · have npart : (sharedProcess G uid v).role (.receive e hd) = .absent := by
                    simp [sharedProcess, PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm vt]
                  simp [Participates, PointToPoint.family, sharedEndpoints, npart, t', vt]
              | inr e' =>
                by_cases ee : e' = e
                · subst e'
                  simp only [Participates, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
                    PointToPoint.port, SerialFIFO.channel, SerialFIFO.single, ↓reduceIte, t']
                  exact ⟨(.receive, hd), rfl, by dsimp; exact ⟨rfl, hq⟩⟩
                · have npart : (PointToPoint.fifo e' : Automaton (List (SharedPacket Node)) (SharedAct Node Edge)).role (.receive e hd) = .absent := by
                    simp [PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port, Ne.symm ee]
                  simp [Participates, PointToPoint.family, npart, sharedQueue, t', ee]
      have stepQueue (h : Nat) (hk : k0 ≤ h) :
          (∃ m t, ρ.events.get? h = some (.receive e (root, m), t)) ∨
          (∃ r' m t, r' ≠ root ∧ ρ.events.get? h = some (.receive e (r', m), t) ∧
            firstRootIdx root (sharedQueue (ρ.stateAt (h + 1)) e) + 1 =
              firstRootIdx root (sharedQueue (ρ.stateAt h) e)) ∨
          firstRootIdx root (sharedQueue (ρ.stateAt (h + 1)) e) =
            firstRootIdx root (sharedQueue (ρ.stateAt h) e) := by
        cases ev : ρ.events.get? h with
        | none =>
          right; right
          simp [Path.stateAt, ev]
        | some pair =>
          rcases pair with ⟨a, t⟩
          have stEq : ρ.stateAt (h + 1) = t := by simp [Path.stateAt, ev]
          have hstep := fair.1.2 h a t ev
          cases a with
          | receive e' p =>
            rcases p with ⟨r', m⟩
            by_cases ee : e' = e
            · subst e'
              have hq := shared_fifo_receive_eq G uid hstep
              by_cases rEq : r' = root
              · subst r'
                exact Or.inl ⟨m, t, rfl⟩
              · right; left
                refine ⟨r', m, t, rEq, rfl, ?_⟩
                rw [stEq, hq]
                simp [firstRootIdx, rEq]
            · right; right
              have hq := shared_fifo_unchanged G uid hstep (fun _ h => by cases h)
                (fun _ h => ee (PointToPoint.Action.receive.inj h).1)
              rw [stEq, hq]
          | send e' p =>
            right; right
            by_cases ee : e' = e
            · subst e'
              have hq := shared_fifo_send_eq G uid hstep
              rw [stEq, hq]
              exact firstRootIdx_append root (sharedQueue (ρ.stateAt h) e) (nonemptyFrom h hk) p
            · have hq := shared_fifo_unchanged G uid hstep
                (fun _ h => ee (PointToPoint.Action.send.inj h).1) (fun _ h => by cases h)
              rw [stEq, hq]
          | respond _ _ | stop _ =>
            right; right
            have hq := shared_fifo_unchanged G uid (e := e) hstep (fun _ h => by cases h) (fun _ h => by cases h)
            rw [stEq, hq]
          | invoke _ x | internal _ x => exact x.elim
      have reachRoot : ∀ idx k, k0 ≤ k → firstRootIdx root (sharedQueue (ρ.stateAt k) e) ≤ idx →
          ∃ j ≥ k, ∃ m t, ρ.events.get? j = some (.receive e (root, m), t) := by
        intro idx
        induction idx with
        | zero =>
          intro k hk hle
          obtain ⟨j, kj, ⟨r', m⟩, t, ev⟩ := physOccurs k
          have walk : ∀ d, (∃ h, k ≤ h ∧ h < k + d ∧ ∃ m' t', ρ.events.get? h = some (.receive e (root, m'), t')) ∨
              firstRootIdx root (sharedQueue (ρ.stateAt (k + d)) e) = 0 := by
            intro d
            induction d with
            | zero => exact Or.inr (Nat.le_zero.mp hle)
            | succ d ih =>
              rcases ih with ⟨h, kh, hd, rest⟩ | zeroAt
              · exact Or.inl ⟨h, kh, Nat.lt_succ_of_lt hd, rest⟩
              · rcases stepQueue (k + d) (hk.trans (Nat.le_add_right k d)) with
                  ⟨m', t', ev'⟩ | ⟨_, _, _, _, _, dec⟩ | same
                · exact Or.inl ⟨k + d, Nat.le_add_right k d, Nat.lt_succ_self _, m', t', ev'⟩
                · omega
                · exact Or.inr (by rw [← Nat.add_assoc]; exact same.trans zeroAt)
          rcases walk (j - k) with ⟨h, kh, _, m', t', ev'⟩ | zeroAtJ
          · exact ⟨h, kh, m', t', ev'⟩
          · rw [Nat.add_sub_of_le kj] at zeroAtJ
            have hq := shared_fifo_receive_eq G uid (fair.1.2 j (.receive e (r', m)) t ev)
            rw [hq] at zeroAtJ
            by_cases rEq : r' = root
            · subst rEq
              exact ⟨j, kj, m, t, ev⟩
            · simp [firstRootIdx, rEq] at zeroAtJ
        | succ idx ih =>
          intro k hk hle
          obtain ⟨j, kj, ⟨r', m⟩, t, ev⟩ := physOccurs k
          have walk : ∀ d, (∃ h, k ≤ h ∧ h < k + d ∧ ∃ m' t', ρ.events.get? h = some (.receive e (root, m'), t')) ∨
              (∃ h, k ≤ h ∧ h < k + d ∧ firstRootIdx root (sharedQueue (ρ.stateAt (h + 1)) e) ≤ idx) ∨
              firstRootIdx root (sharedQueue (ρ.stateAt (k + d)) e) ≤ idx + 1 := by
            intro d
            induction d with
            | zero => exact Or.inr (Or.inr hle)
            | succ d ihd =>
              rcases ihd with ⟨h, kh, hd, rest⟩ | ⟨h, kh, hd, leIdx⟩ | leSucc
              · exact Or.inl ⟨h, kh, Nat.lt_succ_of_lt hd, rest⟩
              · exact Or.inr (Or.inl ⟨h, kh, Nat.lt_succ_of_lt hd, leIdx⟩)
              · rcases stepQueue (k + d) (hk.trans (Nat.le_add_right k d)) with
                  ⟨m', t', ev'⟩ | ⟨_, _, _, _, _, dec⟩ | same
                · exact Or.inl ⟨k + d, Nat.le_add_right k d, Nat.lt_succ_self _, m', t', ev'⟩
                · exact Or.inr (Or.inl ⟨k + d, Nat.le_add_right k d, Nat.lt_succ_self _, by omega⟩)
                · exact Or.inr (Or.inr (by rw [← Nat.add_assoc]; exact same ▸ leSucc))
          rcases walk (j - k) with ⟨h, kh, _, m', t', ev'⟩ | ⟨h, kh, _, leIdx⟩ | leAtJ
          · exact ⟨h, kh, m', t', ev'⟩
          · obtain ⟨j', hj', rest⟩ := ih (h + 1) (hk.trans (kh.trans (Nat.le_succ h))) leIdx
            exact ⟨j', kh.trans ((Nat.le_succ h).trans hj'), rest⟩
          · rw [Nat.add_sub_of_le kj] at leAtJ
            have hq := shared_fifo_receive_eq G uid (fair.1.2 j (.receive e (r', m)) t ev)
            by_cases rEq : r' = root
            · subst rEq; exact ⟨j, kj, m, t, ev⟩
            · have stEq : ρ.stateAt (j + 1) = t := by simp [Path.stateAt, ev]
              have dec' : firstRootIdx root (sharedQueue (ρ.stateAt (j + 1)) e) ≤ idx := by
                rw [stEq]; rw [hq] at leAtJ; simp [firstRootIdx, rEq] at leAtJ; omega
              obtain ⟨j', hj', rest⟩ := ih (j + 1) (hk.trans (kj.trans (Nat.le_succ j))) dec'
              exact ⟨j', kj.trans ((Nat.le_succ j).trans hj'), rest⟩
      intro k
      let k' := max k k0
      obtain ⟨j, hj, m, t, ev⟩ :=
        reachRoot (firstRootIdx root (sharedQueue (ρ.stateAt k') e)) k' (le_max_right k k0) le_rfl
      refine ⟨j, (le_max_left k k0).trans hj, (root, .receive e m), projectState t,
        projectPath_event ρ ev, rfl, m, by simp [PointToPoint.port]⟩

/-- §15.2 Unknown-diameter general-network leader election over a single shared
physical FIFO per directed edge: in every stop-free fair execution of
`sharedNetwork G uid` on a connected network with distinct UIDs, the unique
maximum-UID node `top` elects itself exactly once and no other node ever elects. -/
theorem shared_elects_unique_maximum [Countable Node] [Countable Edge] [Nonempty Node]
    {ρ : Path (SharedConfig Node Edge) (SharedAct Node Edge)}
    (fair : ρ.IsFairExecution (sharedTasks G uid)) (live : NoSharedStops ρ)
    (connected : ∀ i j, Relation.ReflTransGen (Neighbor G) i j)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ k t, ρ.events.get? k = some (.respond top (top, uid top), t) ∧
      ∀ i j s a, ρ.events.get? j = some (a, s) → sharedElects uid i a → i = top ∧ j = k := by
  obtain ⟨fairProj, noStopsProj⟩ := shared_fair_projects G uid fair live
  obtain ⟨k, _, hitProj, uniqProj⟩ :=
    elects_unique_maximum G uid fairProj noStopsProj connected distinct maximum
  cases hk : ρ.events.get? k with
  | none =>
    change (ρ.events.get? k).map _ = some _ at hitProj
    simp [hk] at hitProj
  | some ev =>
    rcases ev with ⟨a, t⟩
    have actEq : projectAct a = (top, .respond top (uid top)) := by
      have := projectPath_event ρ hk
      have eq := this.symm.trans hitProj
      exact congrArg Prod.fst (Option.some.inj eq)
    have aEq : a = .respond top (top, uid top) := by
      cases a with
      | invoke _ x | internal _ x => exact x.elim
      | stop j => exact (live k j t hk).elim
      | send _ p => rcases p with ⟨r, m⟩; simp [projectAct] at actEq
      | receive _ p => rcases p with ⟨r, m⟩; simp [projectAct] at actEq
      | respond j p =>
        rcases p with ⟨r, y⟩
        simp only [projectAct, Prod.mk.injEq, PointToPoint.Action.respond.injEq] at actEq
        obtain ⟨rfl, rfl, rfl⟩ := actEq
        rfl
    subst aEq
    refine ⟨k, t, hk, ?_⟩
    intro i j s a' ev' el
    subst el
    exact uniqProj i j (projectState s) (i, .respond i (uid i)) (projectPath_event ρ ev') rfl


end SharedFIFO

end DistributedAlgorithms.AsyncBroadcastAck

