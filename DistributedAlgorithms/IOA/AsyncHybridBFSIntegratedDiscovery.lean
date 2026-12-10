import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedBoundary

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

/-- The extra bit on each acknowledgment of the physical FIFO. Omitting
work frames here retains the relative order of the acknowledgments. -/
structure Discovery (Node Edge : Type) where
  seen : Node → Bool
  wire : Edge → List Bool

def Discovery.empty : Discovery Node Edge :=
  ⟨fun _ => false, fun _ => []⟩

def Discovery.advance (G : Wiring Node Edge) (s t : Config Node Edge)
    (a : Act Node Edge) (d : Discovery Node Edge) : Discovery Node Edge :=
  match a with
  | .send e .acknowledgment =>
    {d with wire := Function.update d.wire e (d.wire e ++ [d.seen (G.source e)])}
  | .receive e .acknowledgment =>
    { seen := Function.update d.seen (G.target e) (d.seen (G.target e) || (d.wire e).headD false)
      wire := Function.update d.wire e (d.wire e).tail }
  | .receive e (.work (.search _)) =>
    let i := G.target e
    {d with seen := Function.update d.seen i (d.seen i ||
      ((node s i).search.work.distance.isNone && (node t i).search.work.distance.isSome))}
  | _ => d

def discoveryAt (G : Wiring Node Edge) (r : Path (Config Node Edge) (Act Node Edge)) :
    Nat → Discovery Node Edge
  | 0 => .empty
  | n+1 =>
    match r.events.get? n with
    | none => discoveryAt G r n
    | some (a,t) => (discoveryAt G r n).advance G (r.stateAt n) t a

def Discovery.aligned (s : Config Node Edge) (d : Discovery Node Edge) : Prop :=
  ∀ e, (d.wire e).length = (transit s e).countP isAck

theorem discovery_step_aligned {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t)
    {d : Discovery Node Edge} (valid : d.aligned s) :
    (d.advance G s t a).aligned t := by
  intro e
  cases a with
  | invoke _ x => exact x.elim
  | stop | internal | respond =>
    rw [other_channel move (by simp [channelPort])]
    exact valid e
  | send port frame =>
    by_cases here : port = e
    · subst port
      rw [append_frame move,List.countP_append]
      cases frame with
      | acknowledgment => simp [Discovery.advance,valid e,isAck]
      | work job => simpa [Discovery.advance,isAck] using valid e
    · rw [other_channel move (by simp [channelPort,here])]
      cases frame <;> simpa [Discovery.advance,Function.update_of_ne (Ne.symm here)] using valid e
  | receive port frame =>
    by_cases here : port = e
    · subst port
      have prior := valid e
      rw [remove_frame move,List.countP_cons] at prior
      cases frame with
      | acknowledgment =>
        simp only [isAck,ite_true] at prior
        simp [Discovery.advance,List.length_tail]
        omega
      | work job =>
        cases job <;> simpa [Discovery.advance,isAck] using prior
    · rw [other_channel move (by simp [channelPort,here])]
      cases frame with
      | acknowledgment => simpa [Discovery.advance,Function.update_of_ne (Ne.symm here)] using valid e
      | work job => cases job <;> exact valid e

theorem actual_discovery_alignment {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) :
    (discoveryAt G r n).aligned (r.stateAt n) := by
  induction n with
  | zero =>
    intro e
    have empty : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [discoveryAt,Discovery.empty,empty]
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [discoveryAt,Path.stateAt,hit] using ih
    | some a =>
      obtain ⟨event,post⟩ := a
      rw [Path.poststate hit]
      simpa [discoveryAt,hit] using discovery_step_aligned (run.2 _ _ _ hit) ih


end DistributedAlgorithms.HybridBFS.Integrated

