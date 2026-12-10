import DistributedAlgorithms.IOA.AsyncBellmanFordTransfer

namespace DistributedAlgorithms.AsyncBellmanFord.Diamond

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

structure Fork (G : Wiring Node Edge) where
  direct : Edge
  enter : Edge
  exit : Edge
  from_enter : G.source enter = G.source direct
  from_exit : G.source exit = G.target enter
  to_exit : G.target exit = G.target direct
  front_relay : G.source direct ≠ G.target enter
  front_dest : G.source direct ≠ G.target direct
  relay_dest : G.target enter ≠ G.target direct
  distinct_branches : direct ≠ enter
  exit_forward : exit ≠ G.reverse enter

theorem concatenate {A : Automaton State Label} {s t u : State} {a b : List Label}
    (first : Execution A s a t) (second : Execution A t b u) : Execution A s (a++b) u := by
  induction first with
  | nil => exact second
  | cons step _ prior => exact .cons step (prior second)

namespace Fork

abbrev front (f : Fork G) := G.source f.direct
abbrev relay (f : Fork G) := G.target f.enter
abbrev dest (f : Fork G) := G.target f.direct

def outputs (f : Fork G) (d : Edge) : Prop :=
  G.source d = f.dest ∧ d ≠ G.reverse f.direct ∧ d ≠ G.reverse f.exit

def ready (f : Fork G) (s : Config Node Edge) (xs : List ℝ≥0) : Prop :=
  (∀ i, (node s i).stopped = false) ∧
  (∀ d, inTransit s d = []) ∧
  (node s f.front).pending f.direct = xs ∧
  (node s f.front).pending f.enter = xs ∧
  (node s f.relay).pending f.exit = []

def actions (f : Fork G) (m : ℝ≥0) : List (Act Node Edge) :=
  [.send f.direct m,.receive f.direct m,
    .send f.enter m,.receive f.enter m,
    .send f.exit m,.receive f.exit m]

/-- Each input value crosses the expensive route immediately and then
the cheaper route through the relay. The two actual improvements are
appended on the destination's forward ports. -/
theorem one_input (f : Fork G) (s : Config Node Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (costPositive : 0 < w.cost f.direct) (enterZero : w.cost f.enter = 0) (exitZero : w.cost f.exit = 0)
    (ready : f.ready s (m::tail))
    (acceptDest : improves (m+w.cost f.direct) (node s f.dest).distance)
    (acceptRelay : improves m (node s f.relay).distance) :
    ∃ t, Execution (network G root w) s (f.actions m) t ∧ f.ready t tail ∧
      (node t f.dest).distance = some m ∧ (node t f.relay).distance = some m ∧
      (∀ d, f.outputs d → (node t f.dest).pending d =
        (node s f.dest).pending d ++ [m+w.cost f.direct,m]) ∧
      ∀ i, i ≠ f.front → i ≠ f.relay → i ≠ f.dest → node t i = node s i := by
  let first := transfer G w s f.direct m tail
  let second := transfer G w first f.enter m tail
  let finish := transfer G w second f.exit m []
  have startFirst : Execution (network G root w) s [.send f.direct m,.receive f.direct m] first :=
    transfer_execution s f.direct (ready.1 _) ready.2.2.1 (ready.2.1 _)
  have firstFront := transfer_source (w := w) s f.direct m tail f.front_dest
  have firstRelay : node first f.relay = node s f.relay :=
    transfer_other s f.direct m tail (Ne.symm f.front_relay) f.relay_dest
  have firstDest := transfer_improves s f.direct m tail f.front_dest (ready.1 _) acceptDest
  have firstActive := transfer_active (w := w) s f.direct m tail ready.1
  have firstEmpty := transfer_empty (w := w) s f.direct m tail ready.2.1
  have enterWaiting : (node first (G.source f.enter)).pending f.enter = m::tail := by
    rw [f.from_enter,firstFront]
    change Function.update (node s f.front).pending f.direct tail f.enter = m::tail
    rw [Function.update_of_ne (Ne.symm f.distinct_branches),ready.2.2.2.1]
  have startSecond : Execution (network G root w) first [.send f.enter m,.receive f.enter m] second :=
    transfer_execution first f.enter (firstActive _) enterWaiting (firstEmpty _)
  have enterApart : G.source f.enter ≠ G.target f.enter := by
    rw [f.from_enter]
    exact f.front_relay
  have secondFront := transfer_source (w := w) first f.enter m tail enterApart
  rw [f.from_enter] at secondFront
  have secondDest : node second f.dest = node first f.dest :=
    transfer_other first f.enter m tail (by rw [f.from_enter]; exact Ne.symm f.front_dest) (Ne.symm f.relay_dest)
  have secondRelay := transfer_improves first f.enter m tail enterApart (firstActive _)
    (by rw [enterZero,add_zero,firstRelay]; exact acceptRelay)
  have secondActive := transfer_active (w := w) first f.enter m tail firstActive
  have secondEmpty := transfer_empty (w := w) first f.enter m tail firstEmpty
  have exitWaiting : (node second (G.source f.exit)).pending f.exit = [m] := by
    calc
      _ = (node second f.relay).pending f.exit := by rw [f.from_exit]
      _ = (node first f.relay).pending f.exit ++ [m+w.cost f.enter] :=
        secondRelay.2 _ f.from_exit f.exit_forward
      _ = _ := by rw [firstRelay,ready.2.2.2.2,enterZero,add_zero]; rfl
  have startThird : Execution (network G root w) second [.send f.exit m,.receive f.exit m] finish :=
    transfer_execution second f.exit (secondActive _) exitWaiting (secondEmpty _)
  have exitApart : G.source f.exit ≠ G.target f.exit := by
    rw [f.from_exit,f.to_exit]
    exact f.relay_dest
  have finishFront : node finish f.front = node second f.front :=
    transfer_other second f.exit m [] (by rw [f.from_exit]; exact f.front_relay)
      (by rw [f.to_exit]; exact f.front_dest)
  have finishRelay := transfer_source (w := w) second f.exit m [] exitApart
  rw [f.from_exit] at finishRelay
  have finishDest := transfer_improves second f.exit m [] exitApart (secondActive _) (by
    rw [f.to_exit,secondDest,firstDest.1,exitZero,add_zero]
    exact lt_add_of_pos_right m costPositive)
  rw [f.to_exit] at finishDest
  have finishDistance : (node finish f.dest).distance = some m := by
    simpa only [exitZero,add_zero] using finishDest.1
  refine ⟨finish,?_,?_,finishDistance,?_,?_,?_⟩
  · exact concatenate (concatenate startFirst startSecond) startThird
  · refine ⟨transfer_active (w := w) second f.exit m [] secondActive,transfer_empty (w := w) second f.exit m [] secondEmpty,?_,?_,?_⟩
    · rw [finishFront,secondFront,firstFront]
      change Function.update (Function.update (node s f.front).pending f.direct tail) f.enter tail f.direct = tail
      rw [Function.update_of_ne f.distinct_branches,Function.update_self]
    · rw [finishFront,secondFront]
      exact Function.update_self _ _ _
    · rw [finishRelay]
      exact Function.update_self _ _ _
  · rw [finishRelay]
    exact (by simpa only [enterZero,add_zero] using secondRelay.1)
  · intro d output
    rw [finishDest.2 d output.1 output.2.2,
      secondDest,firstDest.2 d output.1 output.2.1,exitZero,add_zero,List.append_assoc]
    rfl
  · intro i firstOther middleOther destOther
    rw [transfer_other second f.exit m [] (by rwa [f.from_exit]) (by rwa [f.to_exit]),
      transfer_other first f.enter m tail (by rwa [f.from_enter]) middleOther,
      transfer_other s f.direct m tail firstOther destOther]

/-- Run the six real actions for each input in order, preserving the
untouched vertices and the emptied physical channels. -/
theorem whole_layer (f : Fork G) (s : Config Node Edge) (packets : List ℝ≥0)
    (positive : 0 < w.cost f.direct) (entryZero : w.cost f.enter = 0) (exitZero : w.cost f.exit = 0)
    (ready : f.ready s packets)
    (gaps : packets.Pairwise (fun earlier later => later+w.cost f.direct < earlier))
    (initialDest : ∀ m ∈ packets, improves (m+w.cost f.direct) (node s f.dest).distance)
    (initialRelay : ∀ m ∈ packets, improves m (node s f.relay).distance) :
    ∃ t, Execution (network G root w) s (packets.flatMap f.actions) t ∧ f.ready t [] ∧
      (∀ d, f.outputs d → (node t f.dest).pending d =
        (node s f.dest).pending d ++ packets.flatMap (fun m => [m+w.cost f.direct,m])) ∧
      ∀ i, i ≠ f.front → i ≠ f.relay → i ≠ f.dest → node t i = node s i := by
  induction packets generalizing s with
  | nil =>
    exact ⟨s,.nil _,ready,fun _ _ => (List.append_nil _).symm,fun _ _ _ _ => rfl⟩
  | cons head tail ih =>
    have sep := List.pairwise_cons.mp gaps
    obtain ⟨middle,one,remaining,newDest,newRelay,appended,untouched⟩ :=
      f.one_input s positive entryZero exitZero ready
        (initialDest head List.mem_cons_self) (initialRelay head List.mem_cons_self)
    obtain ⟨finish,rest,done,out,other⟩ := ih middle remaining sep.2
      (fun m here => by rw [newDest]; exact sep.1 m here)
      (fun m here => by rw [newRelay]; exact lt_of_le_of_lt le_self_add (sep.1 m here))
    refine ⟨finish,concatenate one rest,done,?_,?_⟩
    · intro d isOutput
      rw [out d isOutput,appended d isOutput,List.append_assoc,List.flatMap_cons]
    · intro i front relay dest
      exact (other i front relay dest).trans (untouched i front relay dest)

end Fork
end DistributedAlgorithms.AsyncBellmanFord.Diamond
