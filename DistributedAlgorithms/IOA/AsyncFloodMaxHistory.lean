import DistributedAlgorithms.IOA.AsyncFloodMaxModel
import DistributedAlgorithms.IOA.AsyncFloodMaxReference
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.AsyncFloodMax

open IOA
open IOA.PointToPoint (Topology)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Topology Node Edge} {diameter : Nat} {uid : Node → Nat}
variable {s t : Config Node Edge} {a : Act Node Edge}

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)
abbrev queue (s : Config Node Edge) (e : Edge) : List Packet := s (.inr e)

abbrev Move (G : Topology Node Edge) (diameter : Nat) (uid : Node → Nat)
    (s : Config Node Edge) (a : Act Node Edge) (t : Config Node Edge) :=
  (network G diameter uid).step s a t

def actingNode (G : Topology Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .stop i | .invoke i _ | .internal i _ | .respond i _ => i

theorem acting_step (move : Move G diameter uid s a t) :
    localStep G diameter (uid (actingNode G a)) (actingNode G a) (node s (actingNode G a)) a
      (node t (actingNode G a)) := by
  have step : Participates
      (process G diameter (uid (actingNode G a)) (actingNode G a))
      (node s (actingNode G a)) a (node t (actingNode G a)) := move.2 (.inl (actingNode G a))
  cases a <;>
    simpa [actingNode,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      using step

theorem other_node (move : Move G diameter uid s a t)
    {i : Node} (other : actingNode G a ≠ i) : node t i = node s i := by
  have step : Participates (process G diameter (uid i) i) (node s i) a (node t i) :=
    move.2 (.inl i)
  cases a <;>
    simp_all [actingNode,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

def activeEdge : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem other_queue (move : Move G diameter uid s a t)
    {e : Edge} (other : activeEdge a ≠ some e) : queue t e = queue s e := by
  have step : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) a (queue t e) := move.2 (.inr e)
  cases a <;>
    simp_all [activeEdge,Participates,PointToPoint.fifo,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

theorem send_queue {e : Edge} {m : Packet} (move : Move G diameter uid s (.send e m) t) :
    queue t e = queue s e ++ [m] := by
  have step : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) (.send e m) (queue t e) := move.2 (.inr e)
  simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using step

theorem receive_queue {e : Edge} {m : Packet} (move : Move G diameter uid s (.receive e m) t) :
    queue s e = m :: queue t e := by
  have step : Participates (PointToPoint.fifo e : Automaton (List Packet) (Act Node Edge))
      (queue s e) (.receive e m) (queue t e) := move.2 (.inr e)
  simpa [Participates,PointToPoint.port,LabeledFIFO.channel,SerialFIFO.single,SerialFIFO.channel] using step

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

def prefixOf {A : Type} (f : Nat → A) (count : Nat) : List A :=
  (List.range count).map f

@[simp] theorem prefix_length {A : Type} (f : Nat → A) (count : Nat) :
    (prefixOf f count).length = count := by simp [prefixOf]

theorem prefix_succ {A : Type} (f : Nat → A) (count : Nat) :
    prefixOf f (count+1) = prefixOf f count ++ [f count] := by simp [prefixOf,List.range_succ]

theorem prefix_index {A : Type} (f : Nat → A) {count k : Nat} (valid : k < count) :
    (prefixOf f count)[k]? = some (f k) := by
  simp [prefixOf,valid]

theorem prefix_last {A : Type} (f : Nat → A) (k : Nat) (fallback : A) :
    (prefixOf f (k+1)).getLastD fallback = f k := by
  rw [prefix_succ]
  simp

omit [Fintype Edge] in
theorem store_of_running (before : Local Edge) (e : Edge) (m : Packet)
    (running : before.stopped = false) :
    store e m before =
      {before with incoming := (Function.update before.incoming e (before.incoming e ++ [m]))} := by
  unfold store
  split
  · rename_i blocked
    simp [running] at blocked
  · rfl

section Reference

variable [Fintype Node]

noncomputable def adjacent (G : Topology Node Edge) (u v : Node) : Bool := by
  classical
  exact decide (∃ e, G.source e = u ∧ G.target e = v)

omit [DecidableEq Edge] [Fintype Node] in
theorem adjacent_iff {u v : Node} :
    adjacent G u v = true ↔ ∃ e, G.source e = u ∧ G.target e = v := by
  classical
  simp [adjacent]

noncomputable def estimate (G : Topology Node Edge) (uid : Node → Nat) (i : Node) (k : Nat) : Nat :=
  roundValue (adjacent G) uid k i

noncomputable def refPacket (G : Topology Node Edge) (uid : Node → Nat) (e : Edge) (k : Nat) : Packet :=
  ⟨k,estimate G uid (G.source e) k⟩

structure HistoryOK (G : Topology Node Edge) (diameter : Nat) (uid : Node → Nat)
    (s : Config Node Edge) : Prop where
  running : ∀ i, (node s i).stopped = false
  rounds : ∀ i, ∃ k ≤ diameter, (node s i).values = prefixOf (estimate G uid i) (k+1)
  sentShape : ∀ e, (node s (G.target e)).incoming e ++ queue s e =
    prefixOf (refPacket G uid e) ((node s (G.source e)).sent e)

omit [DecidableEq Edge] in
theorem HistoryOK.local_values (ok : HistoryOK G diameter uid s) (i : Node) :
    nextRound (node s i) ≤ diameter ∧
    (node s i).values = prefixOf (estimate G uid i) (nextRound (node s i)+1) := by
  obtain ⟨k,valid,value⟩ := ok.rounds i
  have eq : nextRound (node s i) = k := by simp [nextRound,value]
  exact ⟨eq.symm ▸ valid,by rw [eq]; exact value⟩

omit [DecidableEq Edge] in
theorem HistoryOK.incoming_packet (ok : HistoryOK G diameter uid s) {e : Edge} {k : Nat}
    (present : k < ((node s (G.target e)).incoming e).length) :
    ((node s (G.target e)).incoming e)[k]? = some (refPacket G uid e k) := by
  have fits : k < (node s (G.source e)).sent e := by
    have length := congrArg List.length (ok.sentShape e)
    simp at length
    omega
  rw [← List.getElem?_append_left present (l₂ := queue s e),ok.sentShape e]
  exact prefix_index _ fits

omit [DecidableEq Edge] in
theorem HistoryOK.hasRound_of_length (ok : HistoryOK G diameter uid s) {i : Node} {e : Edge}
    (mine : G.target e = i) (ready : nextRound (node s i) < ((node s i).incoming e).length) :
    hasRound (node s i) e := by
  subst i
  exact ⟨refPacket G uid e _,ok.incoming_packet ready,rfl⟩

omit [DecidableEq Edge] in
private theorem ref_succ (i : Node) (k : Nat) :
    estimate G uid i (k+1) =
      max (estimate G uid i k) ((inbound G i).sup (fun e => estimate G uid (G.source e) k)) := by
  change (inputs (adjacent G) i).sup (estimate G uid · k) = _
  apply le_antisymm
  · apply Finset.sup_le
    intro u mem
    rcases mem_inputs.mp mem with rfl | edge
    · exact le_max_left ..
    · obtain ⟨e,rfl,target⟩ := adjacent_iff.mp edge
      exact (Finset.le_sup (f := fun e => estimate G uid (G.source e) k) (by simp [inbound,target])).trans
        (le_max_right ..)
  · apply max_le
    · exact Finset.le_sup (f := fun v => estimate G uid v k) (mem_inputs.mpr (Or.inl rfl))
    · apply Finset.sup_le
      intro e mem
      have target : G.target e = i := by simpa [inbound] using mem
      exact Finset.le_sup (f := fun v => estimate G uid v k) (mem_inputs.mpr (Or.inr (adjacent_iff.mpr ⟨e,rfl,target⟩)))

omit [DecidableEq Edge] in
theorem HistoryOK.next_value (ok : HistoryOK G diameter uid s) {i : Node}
    (ready : ∀ e ∈ inbound G i, hasRound (node s i) e) :
    nextValue G i (node s i) = estimate G uid i (nextRound (node s i)+1) := by
  let k := nextRound (node s i)
  have previous : (node s i).values.getLastD 0 = estimate G uid i k := by
    rw [(ok.local_values i).2,prefix_last]
  have input (e : Edge) (mem : e ∈ inbound G i) :
      ((node s i).incoming e)[k]? = some (refPacket G uid e k) := by
    obtain ⟨packet,found,_⟩ := ready e mem
    have valid : k < ((node s i).incoming e).length := List.getElem?_eq_some_iff.mp found |>.choose
    have target : G.target e = i := by simpa [inbound] using mem
    subst i
    exact ok.incoming_packet valid
  rw [ref_succ]
  unfold nextValue
  rw [previous]
  congr 1
  apply Finset.sup_congr rfl
  intro e he
  change (((node s i).incoming e)[k]?.getD ⟨0,0⟩).value = estimate G uid (G.source e) k
  rw [input e he]
  rfl

theorem HistoryOK.step (ok : HistoryOK G diameter uid s) (move : Move G diameter uid s a t)
    (live : ∀ i, a ≠ .stop i) : HistoryOK G diameter uid t := by
  have taken := acting_step move
  cases a <;> simp only [actingNode,localStep] at taken
  case invoke _ x => exact x.elim
  case stop i => exact (live i rfl).elim
  case internal i control =>
    obtain ⟨_,_,limit,ready,changeNode⟩ := taken
    have other (j : Node) (different : i ≠ j) : node t j = node s j := other_node move different
    refine ⟨?_,?_,?_⟩
    · intro j
      by_cases same : i = j
      · subst j
        rw [changeNode]
        exact ok.running i
      · rw [other j same]
        exact ok.running j
    · intro j
      by_cases same : i = j
      · subst j
        refine ⟨nextRound (node s i)+1,limit,?_⟩
        rw [changeNode]
        change (node s i).values ++ [nextValue G i (node s i)] = _
        rw [prefix_succ _ (nextRound (node s i)+1),ok.next_value ready,(ok.local_values i).2]
      · rw [other j same]
        exact ok.rounds j
    · intro e
      have inbox (j : Node) : (node t j).incoming e = (node s j).incoming e := by
        by_cases same : i = j
        · subst j
          rw [changeNode]
        · rw [other j same]
      have sent (j : Node) : (node t j).sent e = (node s j).sent e := by
        by_cases same : i = j
        · subst j
          rw [changeNode]
        · rw [other j same]
      rw [inbox,sent,other_queue move (by simp [activeEdge])]
      exact ok.sentShape e
  case respond i report =>
    obtain ⟨_,_,_,_,_,changeNode⟩ := taken
    have other (j : Node) (different : i ≠ j) : node t j = node s j := other_node move different
    have fields (j : Node) : (node t j).stopped = (node s j).stopped ∧
        (node t j).values = (node s j).values ∧
        (node t j).incoming = (node s j).incoming ∧ (node t j).sent = (node s j).sent := by
      by_cases same : i = j
      · subst j
        rw [changeNode]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [other j same]
        exact ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨fun j => (fields j).1.trans (ok.running j),?_,?_⟩
    · intro j
      rw [(fields j).2.1]
      exact ok.rounds j
    · intro e
      rw [(fields (G.target e)).2.2.1,(fields (G.source e)).2.2.2,other_queue move (by simp [activeEdge])]
      exact ok.sentShape e
  case send e m =>
    obtain ⟨_,_,_,rank,value,changeNode⟩ := taken
    let i := G.source e
    let k := (node s i).sent e
    have packet : m = refPacket G uid e k := by
      have eq : m.round = k := rank
      have fits : k < (node s i).values.length :=
        (List.getElem?_eq_some_iff.mp value).choose |> (fun h => eq ▸ h)
      have valid : k < nextRound (node s i)+1 := by
        have len := congrArg List.length (ok.local_values i).2
        rw [prefix_length] at len
        rwa [len] at fits
      have candidate : (node s i).values[k]? = some (estimate G uid i k) := by
        rw [(ok.local_values i).2]
        exact prefix_index _ valid
      have same : m.value = estimate G uid i k := by
        rw [eq,candidate] at value
        exact (Option.some.inj value).symm
      cases m
      exact congrArg₂ Packet.mk eq same
    have fields (j : Node) : (node t j).stopped = (node s j).stopped ∧
        (node t j).values = (node s j).values ∧
        (node t j).incoming = (node s j).incoming ∧
        (node t j).sent = (if i = j then Function.update (node s j).sent e (m.round+1) else (node s j).sent) := by
      by_cases same : i = j
      · subst j
        simp only [ite_true]
        rw [changeNode]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [same,ite_false]
        rw [other_node move same]
        exact ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨fun j => (fields j).1.trans (ok.running j),?_,?_⟩
    · intro j
      rw [(fields j).2.1]
      exact ok.rounds j
    · intro d
      rw [(fields (G.target d)).2.2.1,(fields (G.source d)).2.2.2]
      by_cases same : d = e
      · subst d
        simp only [i,ite_true,Function.update_self]
        rw [rank,prefix_succ,send_queue move,← List.append_assoc,ok.sentShape e,packet]
      · rw [other_queue move (by simpa [activeEdge,eq_comm] using same)]
        split
        · rw [Function.update_of_ne same]
          exact ok.sentShape d
        · exact ok.sentShape d
  case receive e m =>
    have changeNode : node t (G.target e) = store e m (node s (G.target e)) := taken.2
    rw [store_of_running _ _ _ (ok.running (G.target e))] at changeNode
    have fields (j : Node) : (node t j).stopped = (node s j).stopped ∧
        (node t j).values = (node s j).values ∧
        (node t j).sent = (node s j).sent ∧
        (node t j).incoming =
          if G.target e = j then Function.update (node s j).incoming e ((node s j).incoming e ++ [m])
          else (node s j).incoming := by
      by_cases same : G.target e = j
      · subst j
        simp only [ite_true]
        rw [changeNode]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · simp only [same,ite_false]
        rw [other_node move same]
        exact ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨fun j => (fields j).1.trans (ok.running j),?_,?_⟩
    · intro j
      rw [(fields j).2.1]
      exact ok.rounds j
    · intro d
      rw [(fields (G.target d)).2.2.2,(fields (G.source d)).2.2.1]
      by_cases same : d = e
      · subst d
        simp only [ite_true,Function.update_self]
        rw [List.append_assoc,List.singleton_append,← receive_queue move]
        exact ok.sentShape e
      · rw [other_queue move (by simpa [activeEdge,eq_comm] using same)]
        split
        · rw [Function.update_of_ne same]
          exact ok.sentShape d
        · exact ok.sentShape d

theorem history_ok {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r) (n : Nat) :
    HistoryOK G diameter uid (r.stateAt n) := by
  induction n with
  | zero =>
    have initialNode (i : Node) : node (r.stateAt 0) i = initial (uid i) := run.1 (.inl i)
    have initialQueue (e : Edge) : queue (r.stateAt 0) e = [] := run.1 (.inr e)
    refine ⟨fun i => by rw [initialNode]; rfl,?_,?_⟩
    · intro i
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [initialNode]
      rfl
    · intro e
      rw [initialNode,initialNode,initialQueue]
      rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      apply ih.step (run.2 _ _ _ hit)
      intro i stop
      subst a
      exact live _ _ _ hit

theorem report_iff_maximum {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (live : NoStops r)
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ i, uid i ≤ uid top)
    (covers : ∀ u v, Exposure (adjacent G) diameter u v)
    {k : Nat} {i : Node} {b : Bool} {state : Config Node Edge}
    (hit : r.events.get? k = some (.respond i b,state)) : b = true ↔ i = top := by
  have facts := acting_step (run.2 _ _ _ hit)
  have completed : nextRound (node (r.stateAt k) i) = diameter := facts.2.2.2.1
  have label : b = decide ((node (r.stateAt k) i).values.getLastD 0 = uid i) := facts.2.2.2.2.1
  have values := ((history_ok run live k).local_values i).2
  rw [label,values,completed,prefix_last,decide_eq_true_eq]
  exact roundValue_elects_max_at_diameter distinct maximum covers i


end Reference

end DistributedAlgorithms.AsyncFloodMax
