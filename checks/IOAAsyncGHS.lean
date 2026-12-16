import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryGlobal
import DistributedAlgorithms.IOA.AsyncGHSNoQuietFrontierGlobal
import DistributedAlgorithms.IOA.AsyncGHSFullMessageBoundGlobal
import DistributedAlgorithms.IOA.AsyncGHSTimedLevelStepGlobal
import DistributedAlgorithms.IOA.AsyncGHSObservableElection
import Mathlib.Tactic.IntervalCases

#print axioms DistributedAlgorithms.GHS.Protocol.wave_boundary_certificate_global
#print axioms DistributedAlgorithms.GHS.Protocol.branch_graph_le_mst_global
#print axioms DistributedAlgorithms.GHS.Protocol.noQuietFrontier_global
#print axioms DistributedAlgorithms.GHS.Protocol.fair_execution_reaches_mst_and_core_leader_global
#print axioms DistributedAlgorithms.GHS.Protocol.physical_packets_le_five_n_log_n_of_no_halt_global
#print axioms DistributedAlgorithms.GHS.Protocol.ghs_operational_level_step_global
#print axioms DistributedAlgorithms.GHS.Protocol.ghs_mst_and_core_leader_elapsed_time_from_startup_global
#print axioms DistributedAlgorithms.GHS.Protocol.ghs_mst_and_core_leader_elapsed_time_from_awake_cut_global

namespace DistributedAlgorithms.GHS.Protocol

open IOA

/-- The previous timed entry point required every initialized node to be awake. -/
theorem awakeAtZeroContradiction {Node Port : Type} [DecidableEq Node]
    [DecidableEq Port] [Nonempty Node] {W : WeightedLinks Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (awake : ∀ i, (r.stateAt 0 (.inl i)).phase ≠ .asleep) : False := by
  obtain ⟨i⟩ := ‹Nonempty Node›
  have h : r.start (.inl i) = initial := run.1 (.inl i)
  apply awake i
  change (r.start (.inl i)).phase = .asleep
  rw [h]
  rfl

end DistributedAlgorithms.GHS.Protocol

#print axioms DistributedAlgorithms.GHS.Protocol.awakeAtZeroContradiction

#print axioms DistributedAlgorithms.GHS.Protocol.invoke_wakes_node_global
#print axioms DistributedAlgorithms.GHS.Protocol.startup_awake_cut_global
#print axioms DistributedAlgorithms.GHS.Protocol.ghs_mst_and_core_leader_elapsed_time_from_zero_wakes_global

namespace DistributedAlgorithms.GHS.Protocol.StartupWitness

open IOA
open scoped NNReal

/-! ### Generic Finite-Run Admissibility -/


private lemma stateAt_eq_of_none_ge {S Act : Type} (r : Path S Act) {L : Nat}
    (hNone : ∀ k ≥ L, r.events.get? k = none) :
    ∀ n ≥ L, r.stateAt n = r.stateAt L := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hK : r.events.get? k = none := hNone k hk
    simp only [Path.stateAt, hK, ih]

/-- **Generic finite-run admissibility**:
If a finite path terminates at length `L`, every task is disabled at `r.stateAt L`, and a monotone
clock starting at `0` reaches `time L ≤ D` with `D ≤ b.val` for every bounded task, then every
enabled task at any prefix `n < L` closes at the terminal event `L - 1` (via disabledness in
`Path.Closes`) within `time n + b.val`, and `diverges` holds vacuously. -/
private theorem finite_run_admissible
    {S Act : Type} {A : Automaton S Act} {P : TaskPartition A}
    {r : Path S Act} {bound : P.Task → Option Duration} {time : Nat → ℝ≥0}
    {L : Nat} {D : ℝ≥0}
    (hOrigin : time 0 = 0)
    (hMono : Monotone time)
    (hTimeBound : time L ≤ D)
    (hNone : ∀ k ≥ L, r.events.get? k = none)
    (hLast : L = 0 ∨ (r.events.get? (L - 1)).isSome)
    (hQuiescent : ∀ c : P.Task, ¬ P.Enabled c (r.stateAt L))
    (hCaps : ∀ c b, bound c = some b → D ≤ b.val) :
    r.Admissible P bound time where
  origin := hOrigin
  mono := hMono
  diverges := by
    intro hInf
    have hSome := hInf L
    rw [hNone L le_rfl] at hSome
    cases hSome
  wait := by
    intro c n b hB hEn
    have hn : n < L := by
      by_contra hGe
      have hLe : L ≤ n := Nat.le_of_not_lt hGe
      rw [stateAt_eq_of_none_ge r hNone n hLe] at hEn
      exact hQuiescent c hEn
    have hPos : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le n) hn
    have hLastSome : (r.events.get? (L - 1)).isSome := by
      rcases hLast with rfl | hS
      · exact (Nat.not_lt_zero _ hPos).elim
      · exact hS
    cases hEv : r.events.get? (L - 1) with
    | none =>
      rw [hEv] at hLastSome
      cases hLastSome
    | some ap =>
      rcases ap with ⟨aLast, sLast⟩
      have hSubAdd : (L - 1) + 1 = L := Nat.sub_add_cancel hPos
      have hStateL : r.stateAt L = sLast := by
        rw [← hSubAdd]
        simp only [Path.stateAt, hEv]
      refine ⟨L - 1, by omega, ⟨aLast, sLast, hEv, Or.inr (hStateL ▸ hQuiescent c)⟩, ?_⟩
      rw [hSubAdd]
      calc time L ≤ D := hTimeBound
        _ ≤ b.val := hCaps c b hB
        _ ≤ time n + b.val := le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ time n)

/-- Monotone step clock bounded above by `L`: assigns distinct timestamps `1, 2, ..., L`
to events `0, 1, ..., L - 1` and saturates at `L`. -/
def stepClock (L n : Nat) : ℝ≥0 := ((min n L : Nat) : ℝ≥0)

lemma stepClock_zero (L : Nat) : stepClock L 0 = 0 := by
  simp [stepClock]

lemma stepClock_mono (L : Nat) : Monotone (stepClock L) :=
  fun _ _ h => Nat.cast_le.mpr (min_le_min_right L h)

lemma stepClock_self (L : Nat) : stepClock L L = (L : ℝ≥0) := by
  simp [stepClock]



variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

private lemma fifo_step_send (G : Links Node Port) (p : Port) (q : List Packet) (m : Packet) :
    (PointToPoint.family (endpoints G) (.inr p)).step q (.send p m) (q ++ [m]) := by
  simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
    SerialFIFO.single, SerialFIFO.channel]

private lemma fifo_step_receive (G : Links Node Port) (p : Port) (m : Packet) (tail : List Packet) :
    (PointToPoint.family (endpoints G) (.inr p)).step (m :: tail) (.receive p m) tail := by
  simp [PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
    SerialFIFO.single, SerialFIFO.channel]

private lemma network_role_ne_absent_of_component (G : Links Node Port)
    {c : PointToPoint.Component Node Port} {a : Action Node Port}
    (h : (PointToPoint.family (endpoints G) c).role a ≠ .absent) :
    (network G).role a ≠ .absent := by
  classical
  change familyRole (PointToPoint.family (endpoints G)) a ≠ .absent
  unfold familyRole
  split_ifs with h1 h2 h3
  · decide
  · decide
  · decide
  · exfalso
    cases hr : (PointToPoint.family (endpoints G) c).role a with
    | input => exact h3 ⟨c, hr⟩
    | output => exact h1 ⟨c, hr⟩
    | internal => exact h2 ⟨c, hr⟩
    | absent => exact h hr

def initConfig (_G : Links Node Port) : Config Node Port
  | .inl _ => initial
  | .inr _ => []

private def queueSend (q : List Packet) (m : Packet) : List Packet := q ++ [m]

def applyAction (G : Links Node Port) (s : Config Node Port) :
    Action Node Port → Config Node Port
  | .invoke i () => fun c =>
      match c with
      | .inl j => if j = i then wakeInput G i (s (.inl i)) else s (.inl j)
      | .inr e => s (.inr e)
  | .stop i => fun c =>
      match c with
      | .inl j => if j = i then { s (.inl i) with stopped := true } else s (.inl j)
      | .inr e => s (.inr e)
  | .internal i () => fun c =>
      match c with
      | .inl j => if j = i then handle (G.incident i) G.weight (s (.inl i)) else s (.inl j)
      | .inr e => s (.inr e)
  | .send p m => fun c =>
      match c with
      | .inl j =>
          if j = G.source p then
            match (s (.inl j)).outbox with
            | _ :: tail => { s (.inl j) with outbox := tail }
            | [] => s (.inl j)
          else s (.inl j)
      | .inr e => if e = p then queueSend (s (.inr e)) m else s (.inr e)
  | .receive p m => fun c =>
      match c with
      | .inl j =>
          if j = G.target p then
            { s (.inl j) with inbox := (s (.inl j)).inbox ++ [(G.reverse p, m)] }
          else s (.inl j)
      | .inr e =>
          if e = p then
            match s (.inr e) with
            | _ :: tail => tail
            | [] => []
          else s (.inr e)
  | .respond _ x => x.elim

def StepLegal (G : Links Node Port) (s : Config Node Port) : Action Node Port → Prop
  | .invoke _ () => True
  | .stop _ => True
  | .send p m =>
      (s (.inl (G.source p))).stopped = false ∧
      match (s (.inl (G.source p))).outbox with
      | (q, m') :: _ => q = p ∧ m' = m
      | [] => False
  | .receive p m =>
      match s (.inr p) with
      | m' :: _ => m' = m
      | [] => False
  | .internal i () =>
      (s (.inl i)).stopped = false ∧
      (s (.inl i)).phase ≠ .halted ∧
      (s (.inl i)).inbox ≠ [] ∧
      (s (.inl i)).outbox = []
  | .respond _ x => x.elim

def TraceLegal (G : Links Node Port) : Config Node Port → List (Action Node Port) → Prop
  | _, [] => True
  | s, a :: rest => StepLegal G s a ∧ TraceLegal G (applyAction G s a) rest

def traceEvents (G : Links Node Port) :
    Config Node Port → List (Action Node Port) → List (Action Node Port × Config Node Port)
  | _, [] => []
  | s, a :: rest =>
      let s' := applyAction G s a
      (a, s') :: traceEvents G s' rest


private theorem stepLegal_implies_network_step (G : Links Node Port)
    (s : Config Node Port) (a : Action Node Port) (h : StepLegal G s a) :
    (network G).step s a (applyAction G s a) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke i x =>
    cases x
    refine ⟨network_role_ne_absent_of_component G (c := .inl i) ?_, fun c => ?_⟩
    · rw [PointToPoint.family_role]
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    · unfold Participates
      cases c with
      | inl j =>
        by_cases hji : j = i
        · subst hji
          split
          · rename_i hAbs
            rw [PointToPoint.family_role] at hAbs
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hAbs
          · exact ⟨rfl, by simp [applyAction]⟩
        · split
          · simp [applyAction, hji]
          · rename_i hN
            exfalso; apply hN
            rw [PointToPoint.family_role]
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hji]
      | inr e =>
        split
        · rfl
        · rename_i hN
          exfalso; apply hN
          rw [PointToPoint.family_role]
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
  | stop i =>
    refine ⟨network_role_ne_absent_of_component G (c := .inl i) ?_, fun c => ?_⟩
    · rw [PointToPoint.family_role]
      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
    · unfold Participates
      cases c with
      | inl j =>
        by_cases hji : j = i
        · subst hji
          split
          · rename_i hAbs
            rw [PointToPoint.family_role] at hAbs
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hAbs
          · exact ⟨rfl, by simp [applyAction]⟩
        · split
          · simp [applyAction, hji]
          · rename_i hN
            exfalso; apply hN
            rw [PointToPoint.family_role]
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hji]
      | inr e =>
        split
        · rfl
        · rename_i hN
          exfalso; apply hN
          rw [PointToPoint.family_role]
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
  | internal i x =>
    cases x
    obtain ⟨hStop, hHalt, hIn, hOut⟩ := h
    refine ⟨network_role_ne_absent_of_component G (c := .inl i) ?_, fun c => ?_⟩
    · rw [PointToPoint.family_role]
      simp [PointToPoint.role, PointToPoint.control]
    · unfold Participates
      cases c with
      | inl j =>
        by_cases hji : j = i
        · subst hji
          split
          · rename_i hAbs
            rw [PointToPoint.family_role] at hAbs
            simp [PointToPoint.role, PointToPoint.control] at hAbs
          · exact ⟨rfl, hStop, hHalt, hIn, hOut, by simp [applyAction]⟩
        · split
          · simp [applyAction, hji]
          · rename_i hN
            exfalso; apply hN
            rw [PointToPoint.family_role]
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hji]
      | inr e =>
        split
        · rfl
        · rename_i hN
          exfalso; apply hN
          rw [PointToPoint.family_role]
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]
  | send p m =>
    obtain ⟨hStop, hOutMatch⟩ := h
    cases hOut : (s (.inl (G.source p))).outbox with
    | nil => simp [hOut] at hOutMatch
    | cons hd tail =>
      rcases hd with ⟨q, m'⟩
      simp only [hOut] at hOutMatch
      obtain ⟨hq, hm⟩ := hOutMatch
      subst q
      subst m'
      refine ⟨network_role_ne_absent_of_component G (c := .inl (G.source p)) ?_, fun c => ?_⟩
      · rw [PointToPoint.family_role]
        simp [PointToPoint.role, PointToPoint.control]
      · unfold Participates
        cases c with
        | inl j =>
          by_cases hjs : j = G.source p
          · subst hjs
            split
            · rename_i hAbs
              rw [PointToPoint.family_role] at hAbs
              simp [PointToPoint.role, PointToPoint.control] at hAbs
            · exact ⟨rfl, hStop, tail, hOut, by simp [applyAction, hOut]⟩
          · split
            · simp [applyAction, hjs]
            · rename_i hN
              exfalso; apply hN
              rw [PointToPoint.family_role]
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hjs]
        | inr e =>
          by_cases hep : e = p
          · subst hep
            split
            · rename_i hAbs
              rw [PointToPoint.family_role] at hAbs
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hAbs
            · simpa [applyAction, queueSend] using
                fifo_step_send G e (s (.inr e)) m
          · split
            · simp [applyAction, hep]
            · rename_i hN
              exfalso; apply hN
              rw [PointToPoint.family_role]
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hep]
  | receive p m =>
    change (match (s (.inr p) : List Packet) with
      | m' :: _ => m' = m
      | [] => False) at h
    cases hWire : (s (.inr p) : List Packet) with
    | nil => simp [hWire] at h
    | cons m' tail =>
      simp only [hWire] at h
      subst m'
      refine ⟨network_role_ne_absent_of_component G (c := .inr p) ?_, fun c => ?_⟩
      · rw [PointToPoint.family_role]
        simp [PointToPoint.role, PointToPoint.control]
      · unfold Participates
        cases c with
        | inl j =>
          by_cases hjt : j = G.target p
          · subst hjt
            split
            · rename_i hAbs
              rw [PointToPoint.family_role] at hAbs
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hAbs
            · exact ⟨rfl, by simp [applyAction]⟩
          · split
            · simp [applyAction, hjt]
            · rename_i hN
              exfalso; apply hN
              rw [PointToPoint.family_role]
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hjt]
        | inr e =>
          by_cases hep : e = p
          · subst hep
            split
            · rename_i hAbs
              rw [PointToPoint.family_role] at hAbs
              simp [PointToPoint.role, PointToPoint.control] at hAbs
            · simp only [applyAction]
              rw [hWire]
              exact fifo_step_receive G e m tail
          · split
            · simp [applyAction, hep]
            · rename_i hN
              exfalso; apply hN
              rw [PointToPoint.family_role]
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, Ne.symm hep]


private theorem trace_legal (G : Links Node Port)
    (s : Config Node Port) (actions : List (Action Node Port)) (h : TraceLegal G s actions) :
    (Path.ofList s (traceEvents G s actions)).Legal (network G) := by
  induction actions generalizing s with
  | nil => intro n a u he; simp [Path.ofList, Word.ofList, traceEvents] at he
  | cons a rest ih =>
    intro n act u he
    cases n with
    | zero =>
      change some (a, applyAction G s a) = some (act, u) at he
      cases he
      exact stepLegal_implies_network_step G s a h.1
    | succ n =>
      rw [show traceEvents G s (a :: rest) =
        (a, applyAction G s a) :: traceEvents G (applyAction G s a) rest from rfl, Path.stateAt_cons]
      exact ih _ h.2 n act u he

def mkTracePath (G : Links Node Port) (actions : List (Action Node Port)) :
    Path (Config Node Port) (Action Node Port) :=
  Path.ofList (initConfig G) (traceEvents G (initConfig G) actions)

private theorem trace_isExecution (G : Links Node Port) (actions : List (Action Node Port))
    (h : TraceLegal G (initConfig G) actions) :
    (mkTracePath G actions).IsExecution (network G) := by
  refine ⟨?_, trace_legal G _ _ h⟩
  intro c
  cases c <;> rfl

open SimpleGraph hiding Path

/-- Two-node graph (`Node = Bool`) with one undirected edge and two opposite directed ports
(`Port = Bool`): port `false` runs `false → true`, port `true` runs `true → false`, weight `1`. -/
def twoNodeLinks : Links Bool Bool where
  source := id
  target := (! ·)
  reverse := (! ·)
  reverse_reverse := fun p => by cases p <;> rfl
  source_reverse := fun p => by cases p <;> rfl
  target_reverse := fun p => by cases p <;> rfl
  incident := fun i => [i]
  incident_exact := fun i p => by simp
  incident_nodup := fun i => List.nodup_singleton i
  weight := fun _ => 1
  weight_reverse := fun _ => rfl

def twoNodeWeightedLinks : WeightedLinks Bool Bool where
  toLinks := twoNodeLinks
  graph := ⊤
  edgeWeight := fun _ => 1
  adjacent_iff := by
    intro u v
    cases u <;> cases v
    · simp [twoNodeLinks]
    · exact ⟨fun _ => ⟨false, rfl, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨true, rfl, rfl⟩, fun _ => by decide⟩
    · simp [twoNodeLinks]
  correct_weight := fun _ => rfl

theorem twoNode_connected : twoNodeWeightedLinks.graph.Connected :=
  { preconnected := fun u v => by
      by_cases h : u = v
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable h
    nonempty := ⟨false⟩ }

theorem twoNode_isAcyclic : (⊤ : SimpleGraph Bool).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ u _ h1 c1 =>
    cases c1 with
    | nil => exact h1 rfl
    | @cons _ w _ h2 c2 =>
      cases c2 with
      | nil =>
        have hNodup := hc.edges_nodup
        have hSwap : s(v, u) = s(u, v) := Sym2.eq_swap
        simp [SimpleGraph.Walk.edges, hSwap] at hNodup
      | @cons _ z _ h3 c3 =>
        have hwv : w = v := by
          have hne1 : v ≠ u := h1
          have hne2 : u ≠ w := h2
          cases v <;> cases u <;> cases w <;> simp_all
        subst hwv
        have hSup := hc.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hSup
        exact hSup.2.1 c3.end_mem_support

/-- `⊤` is the unique connected spanning graph on `Bool`. -/
theorem twoNode_spanning_eq_top {U : SimpleGraph Bool}
    (hSpan : GHS.SpanningTree (⊤ : SimpleGraph Bool) U) :
    U = ⊤ := by
  apply le_antisymm hSpan.1
  intro u v huv
  obtain ⟨w⟩ := hSpan.2.connected.preconnected u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ x _ hAdj _ =>
    have hxv : x = v := by
      have hne1 : u ≠ x := hAdj.ne
      have hne2 : u ≠ v := huv
      cases u <;> cases v <;> cases x <;> simp_all
    rwa [← hxv]

theorem twoNode_isMinimumTree :
    GHS.IsMinimumTree twoNodeWeightedLinks.graph twoNodeWeightedLinks.edgeWeight
      twoNodeWeightedLinks.graph := by
  refine ⟨⟨le_rfl, ⟨twoNode_connected, twoNode_isAcyclic⟩⟩, fun U hU => ?_⟩
  have eq := twoNode_spanning_eq_top hU
  rw [eq]
  exact le_rfl

theorem twoNode_distinct :
    Set.InjOn twoNodeWeightedLinks.edgeWeight twoNodeWeightedLinks.graph.edgeSet := by
  have hUnique : ∀ e ∈ (⊤ : SimpleGraph Bool).edgeSet, e = s(false, true) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := he
      cases u <;> cases v <;> simp_all [Sym2.eq_swap]
  intro e1 he1 e2 he2 _
  rw [hUnique e1 he1, hUnique e2 he2]

theorem twoNode_onePort :
    ∀ {e q : Bool},
      twoNodeWeightedLinks.source e = twoNodeWeightedLinks.source q →
      twoNodeWeightedLinks.target e = twoNodeWeightedLinks.target q →
      e = q :=
  fun h _ => h

def twoNodeUid : Bool → Nat
  | false => 0
  | true => 1

theorem twoNodeUid_injective : Function.Injective twoNodeUid := by
  intro a b h
  cases a <;> cases b <;> simp_all [twoNodeUid]

/-- **Complete 20-step executable GHS trace on the connected two-node graph.**
Runs from initial asleep states through external wakes (at distinct indices `0` and `1`),
`connect 0` exchange, `initiate 1 1 .searching` exchange, `report none` exchange, and
final halting of both nodes with all inboxes, outboxes, and wire queues empty. -/
def twoNodeActions : List (Action Bool Bool) :=
  [ .invoke false ()                            -- 0:  node false wakes (outbox := [(false, connect 0)])
  , .invoke true ()                             -- 1:  node true wakes  (outbox := [(true,  connect 0)])
  , .send false (.connect 0)                    -- 2:  false -> wire false
  , .send true (.connect 0)                     -- 3:  true  -> wire true
  , .receive false (.connect 0)                 -- 4:  wire false -> true.inbox
  , .receive true (.connect 0)                  -- 5:  wire true  -> false.inbox
  , .internal false ()                          -- 6:  false handles connect 0 -> emits initiate 1 1 searching
  , .internal true ()                           -- 7:  true  handles connect 0 -> emits initiate 1 1 searching
  , .send false (.initiate 1 1 .searching)      -- 8:  false -> wire false
  , .send true (.initiate 1 1 .searching)       -- 9:  true  -> wire true
  , .receive false (.initiate 1 1 .searching)   -- 10: wire false -> true.inbox
  , .receive true (.initiate 1 1 .searching)    -- 11: wire true  -> false.inbox
  , .internal false ()                          -- 12: false handles initiate -> lvl 1, settled, emits report none
  , .internal true ()                           -- 13: true  handles initiate -> lvl 1, settled, emits report none
  , .send false (.report none)                  -- 14: false -> wire false
  , .send true (.report none)                   -- 15: true  -> wire true
  , .receive false (.report none)               -- 16: wire false -> true.inbox
  , .receive true (.report none)                -- 17: wire true  -> false.inbox
  , .internal false ()                          -- 18: false handles report none -> phase := halted, queues empty
  , .internal true ()                           -- 19: true  handles report none -> phase := halted, queues empty
  ]


private theorem twoNode_traceLegal :
    TraceLegal twoNodeLinks (initConfig twoNodeLinks) twoNodeActions := by
  simp only [TraceLegal, StepLegal, twoNodeActions]
  repeat' constructor
  all_goals trivial


def singletonLinks : Links Unit Empty where
  source := Empty.elim
  target := Empty.elim
  reverse := Empty.elim
  reverse_reverse := fun p => p.elim
  source_reverse := fun p => p.elim
  target_reverse := fun p => p.elim
  incident := fun _ => []
  incident_exact := fun _ p => p.elim
  incident_nodup := fun _ => List.nodup_nil
  weight := Empty.elim
  weight_reverse := fun p => p.elim

def singletonWeightedLinks : WeightedLinks Unit Empty where
  toLinks := singletonLinks
  graph := ⊥
  edgeWeight := fun _ => 0
  adjacent_iff := fun _ _ => ⟨fun h => False.elim h, fun ⟨p, _⟩ => p.elim⟩
  correct_weight := fun p => p.elim

theorem singleton_connected : singletonWeightedLinks.graph.Connected :=
  { preconnected := fun u v => by cases u; cases v; exact SimpleGraph.Reachable.refl ()
    nonempty := ⟨()⟩ }

theorem singleton_isAcyclic : (⊥ : SimpleGraph Unit).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ _ _ hAdj _ => exact hAdj

theorem singleton_isMinimumTree :
    GHS.IsMinimumTree singletonWeightedLinks.graph singletonWeightedLinks.edgeWeight
      singletonWeightedLinks.graph := by
  refine ⟨⟨le_rfl, ⟨singleton_connected, singleton_isAcyclic⟩⟩, fun U hU => ?_⟩
  have hEq : U = ⊥ := le_antisymm hU.1 bot_le
  rw [hEq]
  exact le_rfl

theorem singleton_distinct :
    Set.InjOn singletonWeightedLinks.edgeWeight singletonWeightedLinks.graph.edgeSet := by
  intro e1 he1
  induction e1 using Sym2.ind with
  | _ _ _ => exact False.elim he1

theorem singleton_onePort :
    ∀ {e q : Empty},
      singletonWeightedLinks.source e = singletonWeightedLinks.source q →
      singletonWeightedLinks.target e = singletonWeightedLinks.target q →
      e = q :=
  fun {e} => e.elim

def singletonActions : List (Action Unit Empty) :=
  [ .invoke () () ]  -- 0: sole node wakes and immediately halts (no incident ports), queues empty



private theorem queuesEmpty_disabled (G : Links Node Port) [Countable Node] [Countable Port]
    {s : Config Node Port} (inbox : ∀ i, (s (.inl i)).inbox = [])
    (outbox : ∀ i, (s (.inl i)).outbox = []) (wire : ∀ p, s (.inr p) = []) :
    ∀ c, ¬ (tasks G).Enabled c s := by
  rintro ⟨owner, slot⟩ enabled
  have localEnabled := (family_task_enabled_iff (PointToPoint.compatible (endpoints G))
    (PointToPoint.localTasks (endpoints G) (processTasks G)) s owner slot).1 enabled
  cases owner with
  | inl i =>
    change (processTasks G i).Enabled slot (s (.inl i)) at localEnabled
    obtain ⟨a, t, member, step⟩ := localEnabled
    change localStep G i (s (.inl i)) a t at step
    cases a with
    | internal j x =>
      cases x
      exact step.2.2.2.1 (inbox i)
    | send p m =>
      obtain ⟨_, _, tail, head, _⟩ := step
      rw [outbox i] at head
      cases head
    | invoke | respond | receive | stop => exact member.elim
  | inr p =>
    cases slot
    obtain ⟨a, t, ⟨m, dec⟩, label, same, step⟩ := localEnabled
    rw [dec] at same
    cases same
    have head := ReliableFIFO.step_receive step
    rw [wire p] at head
    cases head

private theorem trace_clock (G : Links Node Port) [Countable Node] [Countable Port]
    (actions : List (Action Node Port)) (nonempty : actions ≠ []) (cap : Duration)
    (time : Nat → ℝ≥0) (origin : time 0 = 0) (mono : Monotone time)
    (deadline : time actions.length ≤ cap.val)
    (disabled : ∀ c, ¬ (tasks G).Enabled c ((mkTracePath G actions).stateAt actions.length)) :
    (mkTracePath G actions).Admissible (tasks G) (fun _ => some cap) time := by
  have length_eq (s : Config Node Port) (xs : List (Action Node Port)) :
      (traceEvents G s xs).length = xs.length := by
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => simp [traceEvents, ih]
  refine finite_run_admissible origin mono deadline ?_ ?_ disabled ?_
  · intro k hk
    change (traceEvents G (initConfig G) actions)[k]? = none
    exact List.getElem?_eq_none (by rwa [length_eq])
  · right
    change (traceEvents G (initConfig G) actions)[actions.length - 1]?.isSome
    have positive : 0 < actions.length := List.length_pos_iff.mpr nonempty
    have idx : actions.length - 1 < (traceEvents G (initConfig G) actions).length := by
      rw [length_eq]
      omega
    simp [List.getElem?_eq_getElem idx]
  · intro _ d eq
    exact le_of_eq (congrArg Subtype.val (Option.some.inj eq))

def twoNodePath := mkTracePath twoNodeLinks twoNodeActions

def twoNodeCap : Duration := ⟨20, by norm_num⟩

def twoNodeClock := stepClock 20

private theorem twoNode_disabled :
    ∀ c, ¬ (tasks twoNodeLinks).Enabled c (twoNodePath.stateAt 20) :=
  queuesEmpty_disabled twoNodeLinks (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> rfl) (fun p => by cases p <;> rfl)

theorem twoNode_execution : twoNodePath.IsExecution (network twoNodeLinks) :=
  trace_isExecution twoNodeLinks twoNodeActions twoNode_traceLegal

theorem twoNode_admissible :
    twoNodePath.Admissible (tasks twoNodeLinks) (fun _ => some twoNodeCap) twoNodeClock :=
  trace_clock twoNodeLinks twoNodeActions (by decide) twoNodeCap twoNodeClock
    (stepClock_zero _) (stepClock_mono _) (by norm_num [twoNodeClock, stepClock, twoNodeCap, twoNodeActions])
    twoNode_disabled

private theorem twoNode_noTail (k : Nat) (hk : 20 ≤ k) :
    twoNodePath.events.get? k = none := by
  apply List.getElem?_eq_none
  exact hk

theorem twoNode_live (n : Nat) (i : Bool) : (twoNodePath.stateAt n (.inl i)).stopped = false := by
  by_cases h : 20 ≤ n
  · rw [stateAt_eq_of_none_ge _ twoNode_noTail n h]
    cases i <;> rfl
  · interval_cases n <;> cases i <;> rfl

theorem twoNode_wakes (i : Bool) :
    ∃ j u, twoNodePath.events.get? j = some (.invoke i (), u) ∧ twoNodeClock (j + 1) ≤ 2 := by
  cases i
  · exact ⟨0, _, rfl, by norm_num [twoNodeClock, stepClock]⟩
  · exact ⟨1, _, rfl, by norm_num [twoNodeClock, stepClock]⟩

theorem twoNode_distinctWakeTimes : twoNodeClock 1 ≠ twoNodeClock 2 := by
  norm_num [twoNodeClock, stepClock]

theorem twoNode_timedMST :
    ∃ m, CompletedJoinGraph twoNodeWeightedLinks twoNodePath m = twoNodeWeightedLinks.graph ∧
      twoNodeClock m ≤ 2 + 2 • OperationalLevelStepCap 2 2 twoNodeCap twoNodeCap twoNodeCap := by
  obtain ⟨m, hm, ht, _⟩ := ghs_mst_and_core_leader_elapsed_time_from_startup_global
    (W := twoNodeWeightedLinks) (time := twoNodeClock) twoNode_execution twoNode_admissible
    twoNode_connected twoNode_isMinimumTree twoNode_distinct twoNode_onePort twoNodeUid
    twoNodeUid_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) twoNode_live twoNode_wakes
  exact ⟨m, hm, ht⟩


/-- The same legal two-node schedule permits equal startup timestamps. -/
def twoNodeLaunchClock (n : Nat) := stepClock 20 (n - 2)

theorem twoNode_simultaneous_timedMST :
    ∃ m, CompletedJoinGraph twoNodeWeightedLinks twoNodePath m = twoNodeWeightedLinks.graph ∧
      twoNodeLaunchClock m ≤ 2 • OperationalLevelStepCap 2 2 twoNodeCap twoNodeCap twoNodeCap := by
  have clock := trace_clock twoNodeLinks twoNodeActions (by decide) twoNodeCap twoNodeLaunchClock
    (stepClock_zero _) (fun _ _ h => stepClock_mono _ (Nat.sub_le_sub_right h _))
    (by norm_num [twoNodeLaunchClock, stepClock, twoNodeCap, twoNodeActions]) twoNode_disabled
  have wakes (i : Bool) : ∃ j u,
      twoNodePath.events.get? j = some (.invoke i (), u) ∧ twoNodeLaunchClock (j + 1) = 0 := by
    cases i
    · exact ⟨0, _, rfl, stepClock_zero _⟩
    · exact ⟨1, _, rfl, stepClock_zero _⟩
  obtain ⟨m, hm, ht, _⟩ := ghs_mst_and_core_leader_elapsed_time_from_zero_wakes_global
    (W := twoNodeWeightedLinks) (time := twoNodeLaunchClock) twoNode_execution clock
    twoNode_connected twoNode_isMinimumTree twoNode_distinct twoNode_onePort twoNodeUid
    twoNodeUid_injective (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) twoNode_live wakes
  exact ⟨m, hm, ht⟩

def singletonPath := mkTracePath singletonLinks singletonActions

def singletonCap : Duration := ⟨1, by norm_num⟩

theorem singleton_execution : singletonPath.IsExecution (network singletonLinks) :=
  trace_isExecution singletonLinks singletonActions (by trivial)

theorem singleton_live (n : Nat) (i : Unit) : (singletonPath.stateAt n (.inl i)).stopped = false := by
  cases i
  cases n with
  | zero => rfl
  | succ n =>
    rw [stateAt_eq_of_none_ge (L := 1) singletonPath (fun k hk => List.getElem?_eq_none hk)
      (n + 1) (by omega)]
    rfl

theorem singleton_admissible :
    singletonPath.Admissible (tasks singletonLinks) (fun _ => some singletonCap) (fun _ => 0) := by
  have disabled : ∀ c, ¬ (tasks singletonLinks).Enabled c (singletonPath.stateAt 1) :=
    queuesEmpty_disabled singletonLinks (fun i => by cases i; rfl) (fun i => by cases i; rfl) (fun p => p.elim)
  exact trace_clock singletonLinks singletonActions (by decide) singletonCap
    (fun _ => 0) rfl (fun _ _ _ => le_rfl) zero_le disabled

theorem singleton_timedMST :
    ∃ m, CompletedJoinGraph singletonWeightedLinks singletonPath m = singletonWeightedLinks.graph := by
  obtain ⟨m, hm, _, _⟩ := ghs_mst_and_core_leader_elapsed_time_from_zero_wakes_global
    (W := singletonWeightedLinks) (time := fun _ => 0)
    singleton_execution singleton_admissible
    singleton_connected singleton_isMinimumTree singleton_distinct singleton_onePort
    (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) singleton_live (fun i => by cases i; exact ⟨0, _, rfl, rfl⟩)
  exact ⟨m, hm⟩

/-- A positive wake delay cannot be treated as an all-wakes-at-zero clock. -/
theorem delayedWake_requires_positive_budget :
    ¬ ∀ i : Bool, ∃ j u,
      twoNodePath.events.get? j = some (.invoke i (), u) ∧ twoNodeClock (j + 1) ≤ 0 := by
  intro wakes
  obtain ⟨j, _, _, deadline⟩ := wakes true
  have early : twoNodeClock 1 ≤ twoNodeClock (j + 1) := stepClock_mono _ (by omega)
  have impossible := early.trans deadline
  norm_num [twoNodeClock, stepClock] at impossible

section Election

open ObservableElection (Event Wire Run Elects)

private def electionEvent {N P : Type} (actions : List (Event N P)) (n : Nat) : Event N P :=
  actions[n]?.getD .advance

private def electionState {N P : Type} [DecidableEq N] [DecidableEq P]
    (W : WeightedLinks N P) (uid : N → Nat) (r : Path (Config N P) (Action N P))
    (actions : List (Event N P)) : Nat → ObservableElection.Config N P
  | 0 => ObservableElection.initial
  | n + 1 => (ObservableElection.step W uid r (electionState W uid r actions n)
      (electionEvent actions n)).getD ObservableElection.initial

private def electionRun {N P : Type} [DecidableEq N] [DecidableEq P]
    (W : WeightedLinks N P) (uid : N → Nat) (r : Path (Config N P) (Action N P))
    (actions : List (Event N P))
    (valid : ∀ n < actions.length, (ObservableElection.step W uid r
      (electionState W uid r actions n) (electionEvent actions n)).isSome)
    (silent : ∀ n ≥ (electionState W uid r actions actions.length).boundary,
      r.events.get? n = none)
    (used : ∀ port, (electionState W uid r actions actions.length).wire port = .used)
    (noAnnouncement : ∀ i, (electionState W uid r actions actions.length).known i
        ≠ some (uid i) ∨ (electionState W uid r actions actions.length).announced i = true) :
    Run W uid r := by
  let s := electionState W uid r actions
  let event := electionEvent actions
  have tail n (later : actions.length ≤ n) : event n = .advance := by
    simp [event, electionEvent, List.getElem?_eq_none later]
  have frame n (later : actions.length ≤ n) :
      (s actions.length).boundary ≤ (s n).boundary ∧
      (s n).known = (s actions.length).known ∧
      (s n).wire = (s actions.length).wire ∧
      (s n).announced = (s actions.length).announced := by
    induction later with
    | refl => simp
    | @step n later ih =>
        have still : r.stateAt (s n).boundary.succ = r.stateAt (s n).boundary := by
          simp only [Path.stateAt, silent _ ih.1]
        have noNomination i : ObservableElection.localNomination W uid r (s n).boundary i = none := by
          simp [ObservableElection.localNomination, ObservableElection.nomination, still]
        have next : s (n + 1) = {s n with boundary := (s n).boundary + 1} := by
          change (ObservableElection.step W uid r (s n) (event n)).getD _ = _
          simp [tail n later, ObservableElection.step, noNomination]
        rw [next]
        exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩
  refine ⟨s, event, rfl, ?_, ?_⟩
  · intro n
    have present : (ObservableElection.step W uid r (s n) (event n)).isSome := by
      by_cases before : n < actions.length
      · exact valid n before
      · simp [tail n (by omega), ObservableElection.step]
    change _ = some ((ObservableElection.step W uid r (s n) (event n)).getD _)
    cases atN : ObservableElection.step W uid r (s n) (event n) with
    | none => simp [atN] at present
    | some next => simp
  · intro a
    cases a with
    | advance => exact Or.inl fun n => ⟨max n actions.length, le_max_left .., tail _ (le_max_right ..)⟩
    | send p =>
        right
        intro n
        let k := max n actions.length
        have wire := (frame k (le_max_right ..)).2.2.1
        refine ⟨k, le_max_left .., ?_⟩
        have now : (s k).wire p = .used := (congrFun wire p).trans (used p)
        simp [ObservableElection.step, now]
    | deliver p =>
        right
        intro n
        let k := max n actions.length
        have wire := (frame k (le_max_right ..)).2.2.1
        have now : (s k).wire p = .used := (congrFun wire p).trans (used p)
        exact ⟨k, le_max_left .., by simp [ObservableElection.step, now]⟩
    | announce i =>
        right
        intro n
        let k := max n actions.length
        have stays := (frame k (le_max_right ..)).2
        refine ⟨k, le_max_left .., ?_⟩
        rcases noAnnouncement i with wrong | already
        · have now : (s k).known i ≠ some (uid i) := fun eq => wrong ((congrFun stays.1 i).symm.trans eq)
          simp [ObservableElection.step, now]
        · have now : (s k).announced i = true := (congrFun stays.2.2 i).trans already
          simp [ObservableElection.step, now]

private def singletonElectionActions : List (Event Unit Empty) :=
  [.advance, .announce ()]

def singletonElectionRun : Run singletonWeightedLinks (fun _ => 7) singletonPath :=
  electionRun singletonWeightedLinks (fun _ => 7) singletonPath singletonElectionActions
    (by intro n hn; change n < 2 at hn; interval_cases n <;> decide)
    (fun k hk => List.getElem?_eq_none hk) (fun p => p.elim) (fun i => by cases i; exact Or.inr rfl)

theorem singleton_election_witness : Elects singletonElectionRun () :=
  ObservableElection.elects_singleton singletonElectionRun singleton_execution
    (fun i => by cases i; exact ⟨1, by decide⟩) ()

private def twoNodeElectionActions : List (Event Bool Bool) :=
  List.replicate 19 .advance ++
    [.send false, .deliver false, .announce true, .advance, .send true, .deliver true]

def twoNodeElectionRun : Run twoNodeWeightedLinks twoNodeUid twoNodePath :=
  electionRun twoNodeWeightedLinks twoNodeUid twoNodePath twoNodeElectionActions
    (by intro n hn; change n < 25 at hn; interval_cases n <;> decide)
    twoNode_noTail (fun p => by cases p <;> rfl)
    (by intro i; cases i; exact Or.inl (by decide); exact Or.inr rfl)

theorem twoNode_election_witness :
    twoNodeElectionRun.event 21 = .announce true ∧
    (∀ i, (twoNodeElectionRun.state 25).known i = some 1) ∧
    ∀ n i, twoNodeElectionRun.event n = .announce i → n = 21 ∧ i = true := by
  refine ⟨rfl, fun i => by cases i <;> rfl, ?_⟩
  intro n i event
  by_cases tail : 25 ≤ n
  · have advance : twoNodeElectionRun.event n = .advance := by
      change electionEvent twoNodeElectionActions n = .advance
      have absent : twoNodeElectionActions[n]? = none := List.getElem?_eq_none tail
      simp [electionEvent, absent]
    rw [advance] at event
    cases event
  · interval_cases n <;> cases i <;>
      first | exact ⟨rfl, rfl⟩ | exact (by decide : twoNodeElectionRun.event _ ≠ .announce _).elim event

theorem twoNode_leader_announces_before_own_halt :
    twoNodeElectionRun.event 21 = .announce true ∧
    (twoNodePath.stateAt (twoNodeElectionRun.state 21).boundary (.inl true)).phase = .settled ∧
    (twoNodePath.stateAt (twoNodeElectionRun.state 21).boundary (.inl false)).phase = .halted := by
  exact ⟨rfl, rfl, rfl⟩

theorem twoNode_election_from_fair_execution :
    ∃ k core birth, CompletedJoinGraph twoNodeWeightedLinks twoNodePath k = twoNodeWeightedLinks.graph ∧
      (∀ x, LogicalParticipationCore twoNodeWeightedLinks twoNodePath k x core birth) ∧
      Elects twoNodeElectionRun (coreLeader twoNodeWeightedLinks twoNodeUid core) := by
  have fair : twoNodePath.IsFairExecution (tasks twoNodeLinks) := by
    refine ⟨twoNode_execution, ?_⟩
    exact (Path.fair_iff_of_finite twoNodePath (tasks twoNodeLinks) rfl).mpr twoNode_disabled
  have woken (i : Bool) : ∃ k, (twoNodePath.stateAt k (.inl i)).phase ≠ .asleep :=
    ⟨2, by cases i <;> decide⟩
  exact ObservableElection.elects_final_core twoNodeElectionRun fair twoNode_connected
    twoNode_distinct twoNode_onePort twoNode_live woken twoNode_isMinimumTree twoNodeUid_injective

theorem twoNode_no_early_election :
    ObservableElection.step twoNodeWeightedLinks twoNodeUid twoNodePath
      (twoNodeElectionRun.state 18) (.announce true) = none := by decide

theorem twoNode_no_repeated_send :
    ObservableElection.step twoNodeWeightedLinks twoNodeUid twoNodePath
      (twoNodeElectionRun.state 25) (.send true) = none := by decide

end Election

end DistributedAlgorithms.GHS.Protocol.StartupWitness

#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_connected
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_isAcyclic
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_spanning_eq_top
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_isMinimumTree
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_distinct
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_onePort
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNodeUid_injective
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_connected
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_isAcyclic
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_isMinimumTree
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_distinct
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_onePort
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_execution
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_admissible
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_live
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_wakes
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_distinctWakeTimes
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_timedMST
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_simultaneous_timedMST
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_execution
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_live
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_admissible
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_timedMST
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.delayedWake_requires_positive_budget

#print axioms DistributedAlgorithms.GHS.Protocol.completedLevels_pos_of_preconnected
#print axioms DistributedAlgorithms.GHS.Protocol.HaltReportTrace.spanning_and_core_global
#print axioms DistributedAlgorithms.GHS.Protocol.fair_execution_eventually_halts_global
#print axioms DistributedAlgorithms.GHS.Protocol.ObservableElection.report_header_has_send
#print axioms DistributedAlgorithms.GHS.Protocol.ObservableElection.nomination_matches_spanning_core
#print axioms DistributedAlgorithms.GHS.Protocol.ObservableElection.elects_final_core
#print axioms DistributedAlgorithms.GHS.Protocol.ObservableElection.elects_singleton
#print axioms DistributedAlgorithms.GHS.Protocol.ObservableElection.Run.extra_sends_le
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.singleton_election_witness
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_election_witness

#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_no_early_election
#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_no_repeated_send

#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_election_from_fair_execution

#print axioms DistributedAlgorithms.GHS.Protocol.StartupWitness.twoNode_leader_announces_before_own_halt
