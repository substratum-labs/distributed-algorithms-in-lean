import DistributedAlgorithms.IOA.AsyncHybridBFSEpochWindow
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedGlobalCost

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
def phaseSentOn (r : Path (Config Node Edge) (Act Node Edge)) (first : Nat) (e : Edge) : Nat → Nat :=
  Word.rank fun k =>
    match r.events.get? (first+k) with
    | some (.send d _,_) => decide (d = e)
    | _ => false

omit [DecidableEq Node] in
theorem phaseSentOn_split (r : Path (Config Node Edge) (Act Node Edge)) (first : Nat)
    (e : Edge) (length tail : Nat) :
    phaseSentOn r first e (length+tail) =
      phaseSentOn r first e length + phaseSentOn r (first+length) e tail := by
  induction tail with
  | zero => rfl
  | succ tail ih =>
    change phaseSentOn r first e (length+tail+1) =
      phaseSentOn r first e length + phaseSentOn r (first+length) e (tail+1)
    simp only [phaseSentOn,Word.rank,Nat.add_assoc] at ih ⊢
    rw [ih]
    exact Nat.add_assoc _ _ _

omit [DecidableEq Node] in
theorem phaseSentOn_snoc_internal (r : Path (Config Node Edge) (Act Node Edge)) (first length : Nat)
    (e : Edge) {i : Node} {c : Command} {s : Config Node Edge}
    (hit : r.events.get? (first+length) = some (.internal i c,s)) :
    phaseSentOn r first e (length+1) = phaseSentOn r first e length := by
  simp [phaseSentOn,Word.rank,hit]

omit [DecidableEq Node] in
def windowSends [Fintype Edge] (r : Path (Config Node Edge) (Act Node Edge)) (first length : Nat) : Nat :=
  ∑ e : Edge, phaseSentOn r first e length

omit [DecidableEq Node] in
theorem windowSends_split [Fintype Edge] (r : Path (Config Node Edge) (Act Node Edge))
    (first length tail : Nat) :
    windowSends r first (length+tail) = windowSends r first length + windowSends r (first+length) tail := by
  simp only [windowSends,phaseSentOn_split,Finset.sum_add_distrib]

omit [DecidableEq Node] in
theorem windowSends_snoc_internal [Fintype Edge] (r : Path (Config Node Edge) (Act Node Edge))
    (first length : Nat) {i : Node} {c : Command} {s : Config Node Edge}
    (hit : r.events.get? (first+length) = some (.internal i c,s)) :
    windowSends r first (length+1) = windowSends r first length := by
  simp only [windowSends,phaseSentOn_snoc_internal r first length _ hit]

omit [DecidableEq Node] in
theorem windowSends_mono [Fintype Edge] (r : Path (Config Node Edge) (Act Node Edge))
    (first : Nat) {a b : Nat} (later : a ≤ b) :
    windowSends r first a ≤ windowSends r first b :=
  Finset.sum_le_sum (fun _ _ => Word.rank_mono _ later)

def roundSendBudget (ports width : Nat) : Nat :=
  2 * (3 * (ports * width) + ports)

omit [DecidableEq Node] in
private theorem projected_send_count {first length : Nat}
    (path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge))
    (events : ∀ k, path.events.get? k = if k < length then
      (r.events.get? (first+k)).bind (phaseEvent epoch) else none)
    (mapped : ∀ k < length, ∃ event label, r.events.get? (first+k) = some event ∧
      blockAction event.1 = some label)
    (e : Edge) (n : Nat) (inside : n ≤ length) :
    Integrated.sentOn e (fun _ => true) path n = phaseSentOn r first e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior := ih (Nat.le_of_succ_le inside)
    obtain ⟨⟨a,t⟩,label,hit,erased⟩ := mapped n inside
    have projected : path.events.get? n = some (label,blockConfig epoch t) := by
      rw [events]
      simp [show n < length from inside,hit,phaseEvent,erased]
    cases a with
    | invoke _ x => exact x.elim
    | stop | respond => contradiction
    | internal i cmd =>
      cases cmd with
      | advance | finish => contradiction
      | block c | close =>
        cases Option.some.inj erased
        simpa [Integrated.sentOn,phaseSentOn,Word.rank,hit,projected] using prior
    | send d p | receive d p =>
      obtain ⟨tag,payload⟩ := p
      cases payload with
      | finish => contradiction
      | work | ack =>
        cases Option.some.inj erased
        simpa [Integrated.sentOn,phaseSentOn,Word.rank,hit,projected] using prior

variable [Fintype Node] [Fintype Edge]

/-- The per-block budget counts every physical tagged send on the actual
window, including acknowledgment payloads, with no loss under erasure. -/
theorem actual_phase_sends_bound {first length : Nat} (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base) :
    (∑ e : Edge, phaseSentOn r first e length) ≤
      2 * (3 * (Fintype.card Edge * width) + Fintype.card Edge) := by
  obtain ⟨path,legal,nonstop,_,events⟩ := actual_phase_execution run noStops start window init
  have mapped (k : Nat) (before : k < length) :
      ∃ event label, r.events.get? (first+k) = some event ∧ blockAction event.1 = some label := by
    obtain ⟨⟨a,t⟩,hit⟩ := Option.isSome_iff_exists.mp (window.present k before)
    obtain ⟨label,maps⟩ := actual_phase_action_maps run noStops start window before hit
    exact ⟨(a,t),label,hit,maps⟩
  have exactCount (e : Edge) := projected_send_count path events mapped e length le_rfl
  simp only [← exactCount]
  exact Integrated.total_physical_sends_bound legal nonstop oldWithin length


end DistributedAlgorithms.HybridBFS.Epochs

