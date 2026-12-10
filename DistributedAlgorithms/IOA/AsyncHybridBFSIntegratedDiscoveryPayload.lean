import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscoveryDecision

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def Discovery.ackPayload (G : Wiring Node Edge) (d : Discovery Node Edge) :
    Act Node Edge → Option Bool
  | .send e .acknowledgment => some (d.seen (G.source e))
  | .receive e .acknowledgment => (d.wire e).head?
  | _ => none

/-- A physical acknowledgment receipt always consumes the oldest
assigned bit. The fallback in the total update is unreachable. -/
theorem acknowledgment_receives_payload
    (run : r.IsExecution (network G root b old parents)) {n : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? n = some (.receive e .acknowledgment,t)) :
    ∃ bit, (discoveryAt G r n).ackPayload G (.receive e .acknowledgment) = some bit ∧
      (discoveryAt G r n).wire e = bit :: (discoveryAt G r (n+1)).wire e ∧
      (discoveryAt G r (n+1)).seen (G.target e) = ((discoveryAt G r n).seen (G.target e) || bit) := by
  have align := actual_discovery_alignment run n e
  rw [remove_frame (run.2 _ _ _ hit),List.countP_cons] at align
  simp only [isAck,ite_true] at align
  let d := discoveryAt G r n
  change (d.wire e).length = _ at align
  cases bits : d.wire e with
  | nil => simp [bits] at align
  | cons bit remaining =>
    refine ⟨bit,?_,?_,?_⟩
    · change (d.wire e).head? = some bit
      simp [bits]
    · change bit :: remaining = bit :: (match r.events.get? n with
        | none => d
        | some (a,next) => d.advance G (r.stateAt n) next a).wire e
      simp [hit,Discovery.advance,bits]
    · change _ = (d.seen (G.target e) || bit)
      change (match r.events.get? n with
        | none => d
        | some (a,next) => d.advance G (r.stateAt n) next a).seen (G.target e) = _
      simp [hit,Discovery.advance,bits]


end DistributedAlgorithms.HybridBFS.Integrated

