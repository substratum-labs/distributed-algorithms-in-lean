import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalCost
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochClockGap
import DistributedAlgorithms.IOA.LabeledFIFOProjection
import Mathlib.Data.Fintype.Sum

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem terminal_send_after_root_finish (run : r.IsExecution (network G root width))
    {n j : Nat} (cut : ClosedCut G root (r.stateAt n)) {e : Edge} {tag : Nat} {t : Config Node Edge}
    (hit : r.events.get? j = some (.send e ⟨tag,.finish⟩,t)) : n < j := by
  by_contra! early
  have physical := actor_step (run.2 _ _ _ hit)
  have done : (node (r.stateAt j) (G.source e)).finished = true := physical.2.2.2.1
  obtain ⟨k,before,u,finish⟩ := finish_flag_has_root_event run j (G.source e) done
  have rootDone := root_finished_after_finish run finish
  have contradictionAt := finished_persists run ((Nat.succ_le_of_lt before).trans early) rootDone
  rw [cut.unfinished] at contradictionAt
  contradiction

private theorem terminal_receive_once (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n j k : Nat} {e : Edge} {tag tag' : Nat} {s t u : Config Node Edge}
    (finish : r.events.get? n = some (.internal root .finish,u))
    (cut : ClosedCut G root (r.stateAt n))
    (first : r.events.get? j = some (.receive e ⟨tag,.finish⟩,s))
    (second : r.events.get? k = some (.receive e ⟨tag',.finish⟩,t)) :
    j = k := by
  obtain ⟨a,_,v,firstSent,rankA⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root width) r e run first
  obtain ⟨b,_,w,secondSent,rankB⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root width) r e run second
  have same : a = b := by
    rcases lt_trichotomy a b with earlier | equal | later
    · exact (terminal_send_at_most_once run noStops finish cut
        (terminal_send_after_root_finish run cut firstSent) earlier firstSent secondSent).elim
    · exact equal
    · exact (terminal_send_at_most_once run noStops finish cut
        (terminal_send_after_root_finish run cut secondSent) later secondSent firstSent).elim
  rw [same,rankB] at rankA
  let fifo : Automaton (List Packet) (Act Node Edge) := PointToPoint.fifo e
  let coord (s : Config Node Edge) : List Packet := s (.inr e)
  have exec : (r.project fifo coord).IsExecution fifo :=
    family_execution_projection (PointToPoint.compatible (endpoints G root width)) r run (.inr e)
  have strict (a b : Nat) (earlier : a < b) {p : Packet} {s : Config Node Edge}
      (hit : r.events.get? a = some (.receive e p,s)) :
      (PointToPoint.linkReceived r e a).length < (PointToPoint.linkReceived r e b).length :=
    LabeledFIFO.projected_receive_rank_strict (decode := PointToPoint.port e) (coord := coord)
      exec (m := p) earlier hit (by simp [PointToPoint.port])
  rcases lt_trichotomy j k with earlier | equal | later
  · exact (Nat.ne_of_lt (strict j k earlier first) rankA.symm).elim
  · exact equal
  · exact (Nat.ne_of_lt (strict k j later second) rankA).elim

variable [Fintype Node] [Fintype Edge]

/-- Once the root finishes, the execution has at most E sends, E receives,
and N outputs. The bound is on positions of present actual events. -/
theorem terminal_event_count_bound (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    {n : Nat} (done : finishedAt r G root n) (length : Nat)
    (present : ∀ j < length, (r.events.get? (n+1+j)).isSome) :
    length ≤ 2*Fintype.card Edge + Fintype.card Node := by
  classical
  obtain ⟨⟨t,finish⟩,snapshot,cut,running,epochs⟩ := done
  let full : finishedAt r G root n := ⟨⟨t,finish⟩,snapshot,cut,running,epochs⟩
  have eventAt (j : Fin length) : ∃ a s, r.events.get? (n+1+j.val) = some (a,s) ∧
      TerminalStep G (r.stateAt (n+1+j.val)) s a := by
    obtain ⟨⟨a,s⟩,hit⟩ := Option.isSome_iff_exists.mp (present j j.isLt)
    have post := terminal_from_root_finish run noStops finish cut (n+1+j.val) (by omega)
    exact ⟨a,s,hit,terminal_step_kind post (run.2 _ _ _ hit) (fun i equal => noStops _ i _ (equal ▸ hit))⟩
  let key (a : Act Node Edge) : Edge ⊕ (Edge ⊕ Node) := match a with
    | .send e _ => .inl e
    | .receive e _ => .inr (.inl e)
    | .respond i _ | .internal i _ | .invoke i _ | .stop i => .inr (.inr i)
  let encoding (j : Fin length) : Edge ⊕ (Edge ⊕ Node) := key (eventAt j).choose
  have timeInjective (j k : Nat) {a b : Act Node Edge} {s t : Config Node Edge}
      (first : r.events.get? j = some (a,s)) (second : r.events.get? k = some (b,t))
      (firstKind : TerminalStep G (r.stateAt j) s a)
      (secondKind : TerminalStep G (r.stateAt k) t b) (equal : key a = key b)
      (pastJ : n < j) (pastK : n < k) :
      j = k := by
    cases firstKind <;> cases secondKind <;> simp [key] at equal
    · rename_i firstPort firstTag firstPost secondPort secondTag secondPost
      subst secondPort
      rcases lt_trichotomy j k with earlier | matchTime | later
      · exact (terminal_send_at_most_once run noStops finish cut pastJ earlier first second).elim
      · exact matchTime
      · exact (terminal_send_at_most_once run noStops finish cut pastK later second first).elim
    · rename_i firstPort firstTag firstPost secondPort secondTag secondPost
      subst secondPort
      exact terminal_receive_once run noStops finish cut first second
    · rename_i firstNode firstDepth firstLabel firstFresh firstPost secondNode secondDepth secondLabel secondFresh secondPost
      subst secondNode
      rcases lt_trichotomy j k with earlier | matchTime | later
      · exact (no_second_terminal_output run noStops full earlier first second).elim
      · exact matchTime
      · exact (no_second_terminal_output run noStops full later second first).elim
  have injective : Function.Injective encoding := by
    intro j k equal
    have jFacts := (eventAt j).choose_spec.choose_spec
    have kFacts := (eventAt k).choose_spec.choose_spec
    have same := timeInjective (n+1+j.val) (n+1+k.val)
      jFacts.1 kFacts.1 jFacts.2 kFacts.2 equal (by omega) (by omega)
    apply Fin.ext
    omega
  have cardinal := Fintype.card_le_of_injective encoding injective
  simpa [Fintype.card_sum,two_mul,Nat.add_assoc] using cardinal

variable [Countable Node] [Countable Edge]
variable {time : Nat → ℝ≥0} {bound : (tasks G root width).Task → Option Duration}

/-- All events after root finish, including final distance outputs, fit
within this terminal time budget under uniform physical task deadlines. -/
theorem terminal_window_elapsed_bound (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (clock : r.Admissible (tasks G root width) bound time)
    {δ : ℝ≥0} (cap : ∀ c, ∃ b, bound c = some b ∧ b.val ≤ δ)
    {n : Nat} (done : finishedAt r G root n) (length : Nat)
    (present : ∀ j < length, (r.events.get? (n+1+j)).isSome) :
    time (n+1+length) ≤ time (n+1) + ((2*Fintype.card Edge+Fintype.card Node : Nat) : ℝ≥0)*δ := by
  have count := terminal_event_count_bound run noStops done length present
  apply (actual_window_time_bound run noStops clock cap (n+1) length present).trans
  gcongr


end DistributedAlgorithms.HybridBFS.Epochs

