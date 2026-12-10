import DistributedAlgorithms.IOA.AsyncHybridBFSWork

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {b : Block} {old : Node → Option Nat} {parents : Node → Option Edge}

abbrev node (s : Config Node Edge) (i : Node) : WorkState Edge := s (.inl i)
abbrev transit (s : Config Node Edge) (e : Edge) : List Frame := s (.inr e)

def owner (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .stop i | .invoke i _ | .respond i _ | .internal i _ => i

theorem owner_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G b old parents).step s a t) :
    localStep G b (owner G a) (node s (owner G a)) a (node t (owner G a)) := by
  have part : Participates (process G b old parents (owner G a))
      (node s (owner G a)) a (node t (owner G a)) := move.2 (.inl (owner G a))
  cases a <;>
    simpa [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem receive_step {s t : Config Node Edge} {e : Edge} {m : Frame}
    (move : (network G b old parents).step s (.receive e m) t) :
    localStep G b (G.target e) (node s (G.target e)) (.receive e m) (node t (G.target e)) :=
  owner_step move

theorem other_node {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G b old parents).step s a t) {i : Node} (different : owner G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G b old parents i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;> simp_all [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

def trafficPort : Act Node Edge → Option Edge
  | .send e _ | .receive e _ => some e
  | _ => none

theorem channel_unchanged {s t : Config Node Edge} {a : Act Node Edge} {e : Edge}
    (move : (network G b old parents).step s a t) (off : trafficPort a ≠ some e) :
    transit t e = transit s e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) a (transit t e) := move.2 (.inr e)
  cases a <;> simp_all [trafficPort,Participates,PointToPoint.fifo,
    LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single]

theorem sent_appends {s t : Config Node Edge} {e : Edge} {m : Frame}
    (move : (network G b old parents).step s (.send e m) t) :
    transit t e = transit s e ++ [m] := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.send e m) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

theorem received_removes {s t : Config Node Edge} {e : Edge} {m : Frame}
    (move : (network G b old parents).step s (.receive e m) t) :
    transit s e = m :: transit t e := by
  have h : Participates (PointToPoint.fifo e : Automaton (List Frame) (Act Node Edge))
      (transit s e) (.receive e m) (transit t e) := move.2 (.inr e)
  simpa [Participates,LabeledFIFO.channel,PointToPoint.port,SerialFIFO.single,SerialFIFO.channel] using h

variable {r : Path (Config Node Edge) (Act Node Edge)}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i s, r.events.get? k ≠ some (.stop i,s)

theorem nodes_running (run : r.IsExecution (network G b old parents)) (live : NoStops r) (k : Nat) (i : Node) :
    (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start]
    rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G act = i
      · subst i
        have action := owner_step step
        cases act with
        | stop j => exact (live k j t hit).elim
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := action
          rw [post]; exact ih
        | receive e m =>
          obtain ⟨_,post⟩ := action
          rw [post,ih]
          rfl
      · rw [other_node step here]
        exact ih

theorem old_label_preserved (run : r.IsExecution (network G b old parents))
    (i : Node) {d : Nat} (original : old i = some d) (within : d ≤ b.base) (k : Nat) :
    (node (r.stateAt k) i).search.distance = some d ∧
      (node (r.stateAt k) i).search.parent = parents i := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial G b old parents i := run.1 (.inl i)
    rw [start]
    simp [initial,seed]
    split <;> simp [original]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨act,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G act = i
      · subst i
        have action := owner_step step
        cases act with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop _ =>
          obtain ⟨_,post⟩ := action
          rw [post]; exact ih
        | send e m =>
          obtain ⟨_,_,_,_,post⟩ := action
          rw [post]; exact ih
        | receive e m =>
          obtain ⟨_,post⟩ := action
          rw [post]
          split
          · exact ih
          · rw [settled_distance_unchanged _ b e m _ ih.1 within]
            exact ih
      · rw [other_node step here]
        exact ih

end DistributedAlgorithms.HybridBFS
