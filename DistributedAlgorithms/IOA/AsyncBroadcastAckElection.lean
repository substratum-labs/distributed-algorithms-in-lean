import DistributedAlgorithms.IOA.AsyncBroadcastAckProgress
namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable (G : Wiring Node Edge) (uid : Node → Nat)

abbrev TaggedAction (Node Edge : Type) := Node × Act Node Edge
abbrev TaggedState (Node Edge : Type) := Node → Config Node Edge

/-- Each root runs its own logical instance. The root tag separates all
messages, outputs and fairness obligations belonging to different instances. -/
noncomputable def instanceAt (root : Node) : Automaton (Config Node Edge) (TaggedAction Node Edge) where
  role a := if a.1 = root then (network G root (uid root) uid).role a.2 else .absent
  initial := (network G root (uid root) uid).initial
  step s a t := a.1 = root ∧ (network G root (uid root) uid).step s a.2 t
  initialized := (network G root (uid root) uid).initialized
  step_labeled := by
    intro s a t step
    simpa [step.1] using (network G root (uid root) uid).step_labeled step.2
  input_enabled := by
    intro s a en
    have atRoot : a.1 = root := by
      by_contra different
      simp [different] at en
    have accepts : (network G root (uid root) uid).role a.2 = .input := by
      simpa [atRoot] using en
    obtain ⟨u,move⟩ := (network G root (uid root) uid).input_enabled s a.2 accepts
    exact ⟨u,atRoot,move⟩

def instanceTasks (root : Node) : TaskPartition (instanceAt G uid root) where
  Task := (tasks G root (uid root) uid).Task
  member job a := a.1 = root ∧ (tasks G root (uid root) uid).member job a.2
  nonempty job := by
    obtain ⟨a,belongs⟩ := (tasks G root (uid root) uid).nonempty job
    exact ⟨(root,a),rfl,belongs⟩
  covers a := by
    by_cases atRoot : a.1 = root
    · simpa [LocallyControlled,instanceAt,atRoot] using (tasks G root (uid root) uid).covers a.2
    · simp [LocallyControlled,instanceAt,atRoot]
  disjoint left right := (tasks G root (uid root) uid).disjoint left.2 right.2

omit [Fintype Node] in
theorem instances_compatible : FamilyCompatible (instanceAt G uid) where
  pairwise i j off a := by
    by_cases first : a.1 = i
    · simp [instanceAt,first,off]
    · by_cases second : a.1 = j
      · simp [instanceAt,second,Ne.symm off]
      · simp [instanceAt,first,second]
  finite_participation a := by
    by_cases present : (network G a.1 (uid a.1) uid).role a.2 ≠ .absent
    · refine ⟨[a.1],fun i => ?_⟩
      by_cases here : a.1 = i
      · subst i
        simp [instanceAt,present]
      · simp [instanceAt,here,Ne.symm here]
    · refine ⟨[],fun i => ?_⟩
      push Not at present
      by_cases here : a.1 = i
      · subst i
        simp [instanceAt,present]
      · simp [instanceAt,here]

noncomputable def electionNetwork : Automaton (TaggedState Node Edge) (TaggedAction Node Edge) :=
  familyProduct (instanceAt G uid) (instances_compatible G uid)

noncomputable def electionTasks : TaskPartition (electionNetwork G uid) :=
  familyTaskPartition (instances_compatible G uid) (instanceTasks G uid)

private def dropTags (ρ : Path (Config Node Edge) (TaggedAction Node Edge)) :
    Path (Config Node Edge) (Act Node Edge) :=
  ⟨ρ.start,⟨fun n => (ρ.events.get? n).map (fun event => (event.1.2,event.2)),
    fun lt present => by
      simp only [Option.isSome_map] at present ⊢
      exact ρ.events.noHoles lt present⟩⟩

omit [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem drop_state (ρ : Path (Config Node Edge) (TaggedAction Node Edge)) (k : Nat) :
    (dropTags ρ).stateAt k = ρ.stateAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases scene : ρ.events.get? k with
    | none => simpa [Path.stateAt,dropTags,scene] using ih
    | some e => simp [Path.stateAt,dropTags,scene]

omit [Fintype Node] [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] in
private theorem drop_event (ρ : Path (Config Node Edge) (TaggedAction Node Edge))
    {j : Nat} {a : Act Node Edge} {t : Config Node Edge} :
    (dropTags ρ).events.get? j = some (a,t) ↔
      ∃ tag, ρ.events.get? j = some ((tag,a),t) := by
  change (ρ.events.get? j).map (fun event => (event.1.2,event.2)) = some (a,t) ↔ _
  cases h : ρ.events.get? j with
  | none => simp
  | some e =>
    obtain ⟨⟨tag,b⟩,s⟩ := e
    simp

private theorem drop_fair {i : Node} {ρ : Path (Config Node Edge) (TaggedAction Node Edge)}
    (fair : ρ.IsFairExecution (instanceTasks G uid i)) :
    (dropTags ρ).IsFairExecution (tasks G i (uid i) uid) := by
  refine ⟨⟨fair.1.1,?_⟩,?_⟩
  · intro j a t hit
    obtain ⟨tag,seen⟩ := (drop_event ρ).mp hit
    rw [drop_state]
    exact (fair.1.2 _ _ _ seen).2
  · intro job
    rcases fair.2 job with occurs | disabled
    · left
      intro k
      obtain ⟨j,later,a,t,seen,member⟩ := occurs k
      exact ⟨j,later,a.2,t,(drop_event ρ).mpr ⟨a.1,seen⟩,member.2⟩
    · right
      intro k
      obtain ⟨j,later,off⟩ := disabled k
      refine ⟨j,later,?_⟩
      rintro ⟨a,t,belongs,move⟩
      rw [drop_state] at move
      exact off ⟨(i,a),t,⟨rfl,belongs⟩,rfl,move⟩

def NoTaggedStops (ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)) : Prop :=
  ∀ k tag i t, ρ.events.get? k ≠ some ((tag,.stop i),t)

omit [Fintype Node] in
private theorem projected_no_stops
    {ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)} (live : NoTaggedStops ρ) (i : Node) :
    NoStops (dropTags (ρ.project (instanceAt G uid i) (fun s => s i))) := by
  intro k u t hit
  obtain ⟨tag,seen⟩ := (drop_event _).mp hit
  obtain ⟨j,s,global,_,_,_⟩ := (ρ.project_event_iff _ _ _ _ _).mp seen
  exact live j tag u s global

private theorem component_event
    {ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)}
    (fair : ρ.IsFairExecution (electionTasks G uid)) (i : Node)
    {a : Act Node Edge} {j : Nat} {s : Config Node Edge}
    (hit : (dropTags (ρ.project (instanceAt G uid i) (fun t => t i))).events.get? j = some (a,s)) :
    ∃ k t, ρ.events.get? k = some ((i,a),t) := by
  obtain ⟨tag,seen⟩ := (drop_event _).mp hit
  have projected := family_fair_execution_projection (instances_compatible G uid) (instanceTasks G uid) ρ fair i
  have same : tag = i := (projected.1.2 _ _ _ seen).1
  subst tag
  obtain ⟨k,t,source,_,_,_⟩ := (ρ.project_event_iff _ _ _ _ _).mp seen
  exact ⟨k,t,source⟩

private theorem report_signature {ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)}
    (fair : ρ.IsFairExecution (electionTasks G uid)) {i : Node} {k m : Nat} {t : TaggedState Node Edge}
    (hit : ρ.events.get? k = some ((i,.respond i m),t)) :
    signature (instanceAt G uid i) (i,.respond i m) = true := by
  by_contra! silent
  have role : (instanceAt G uid i).role (i,.respond i m) = .absent := by
    simpa [signature] using silent
  apply (fair.1.2 _ _ _ hit).1
  apply (familyRole_absent_iff _ _).mpr
  intro j
  by_cases same : i = j
  · subst j
    exact role
  · simp [instanceAt,same]

/-- A self-election is the actual tagged completion whose result equals
the announcing root's own identifier. -/
def elects (uid : Node → Nat) (i : Node) (a : TaggedAction Node Edge) : Prop :=
  a = (i,.respond i (uid i))

/-- Running one rooted broadcast per process on separately tagged
logical FIFO streams elects exactly the maximum identifier. No node
uses the diameter or the size of the communication graph. -/
theorem elects_unique_maximum
    {ρ : Path (TaggedState Node Edge) (TaggedAction Node Edge)}
    (fair : ρ.IsFairExecution (electionTasks G uid)) (live : NoTaggedStops ρ)
    (connected : ∀ i j, Relation.ReflTransGen (Neighbor G) i j)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ k t, ρ.events.get? k = some ((top,.respond top (uid top)),t) ∧
      ∀ i j s a, ρ.events.get? j = some (a,s) → elects uid i a → i = top ∧ j = k := by
  have localFair (i : Node) := family_fair_execution_projection
    (instances_compatible G uid) (instanceTasks G uid) ρ fair i
  obtain ⟨q,m,s,said,_,⟨source,origin⟩⟩ := fair_root_completes
    (drop_fair G uid (localFair top)) (projected_no_stops G uid live top) (connected top)
  have localRun := (drop_fair G uid (localFair top)).1
  have lower := ((root_report_maximum localRun (connected top) said).1 top).2
  have valueEq : m = uid top := Nat.le_antisymm (origin.trans_le (maximum source)) lower
  rw [valueEq] at said
  obtain ⟨k,t,report⟩ := component_event G uid fair top said
  refine ⟨k,t,report,?_⟩
  intro i j u a seen chosen
  change a = (i,.respond i (uid i)) at chosen
  subst a
  have retain (h : Nat) (state : TaggedState Node Edge)
      (hit : ρ.events.get? h = some ((i,.respond i (uid i)),state)) :
      (dropTags (ρ.project (instanceAt G uid i) (fun s => s i))).events.get?
          (ρ.localCount (instanceAt G uid i) h) = some (.respond i (uid i),state i) := by
    exact (drop_event _).mpr ⟨i,(ρ.project_event_iff _ _ _ _ _).mpr
      ⟨h,state,hit,report_signature G uid fair hit,rfl,rfl⟩⟩
  have atI := retain j u seen
  have bound := ((root_report_maximum (drop_fair G uid (localFair i)).1 (connected i) atI).1 top).2
  have same : i = top := distinct (Nat.le_antisymm (maximum i) bound)
  subst i
  have eq := root_reports_once (drop_fair G uid (localFair top)).1 atI (retain k t report)
  have ranks (pos : Nat) (state : TaggedState Node Edge)
      (hit : ρ.events.get? pos = some ((top,.respond top (uid top)),state)) :
      (ρ.events.get? pos).any (fun e => signature (instanceAt G uid top) e.1) = true := by
    rw [hit]
    exact report_signature G uid fair hit
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j k with before | same | after
  · have strict : ρ.localCount (instanceAt G uid top) (j+1) ≤ ρ.localCount (instanceAt G uid top) k :=
      Word.rank_mono _ (Nat.succ_le_of_lt before)
    simp only [Path.localCount,Word.rank,ranks j u seen,ite_true] at strict eq
    omega
  · exact same
  · have strict : ρ.localCount (instanceAt G uid top) (k+1) ≤ ρ.localCount (instanceAt G uid top) j :=
      Word.rank_mono _ (Nat.succ_le_of_lt after)
    simp only [Path.localCount,Word.rank,ranks k t report,ite_true] at strict eq
    omega

end DistributedAlgorithms.AsyncBroadcastAck
